"""Unit & end-to-end protocol tests for the lean-image-meta differential testing harness."""

from __future__ import annotations

import json
import stat
import sys
from pathlib import Path

from diff_fuzz import delta_minimize, run_dos_suite
from oracle import (
    BrokenDummyEngine,
    LeanImageMetaCliEngine,
    PillowSvgEngine,
    _parse_batch_framed_stdout,
    parse_svg_oracle,
)


def test_svg_css_units_and_viewbox() -> None:
    r1 = parse_svg_oracle(b'<svg width="72pt" height="2in"></svg>')
    assert r1 is not None and r1.ok and r1.info is not None
    assert (r1.info.width, r1.info.height) == (96, 192)

    r2 = parse_svg_oracle(b'<svg width="100%" viewBox="0 0 320 180"></svg>')
    assert r2 is not None and r2.ok and r2.info is not None
    assert (r2.info.width, r2.info.height) == (320, 180)

    r3 = parse_svg_oracle(b"<svg><rect/></svg>")
    assert r3 is not None and not r3.ok


def test_dos_suite_safe_on_pillow() -> None:
    assert run_dos_suite(PillowSvgEngine(), timeout_s=3.0) is True


def test_batch_protocol_and_mock_image_meta_cli(tmp_path: Path) -> None:
    p_ok = json.dumps(
        {
            "format": "jpeg",
            "width": 80,
            "height": 50,
            "orientation": 6,
            "displayWidth": 50,
            "displayHeight": 80,
            "hasAlpha": False,
            "animated": False,
        }
    ).encode("utf-8")
    p_err = "unsupported format".encode("utf-8")
    stream = (
        f"===CASE a OK {len(p_ok)}\n".encode("utf-8")
        + p_ok
        + b"\n"
        + f"===CASE b ERR {len(p_err)}\n".encode("utf-8")
        + p_err
        + b"\n"
    )
    assert _parse_batch_framed_stdout(stream) == {"a": (True, p_ok), "b": (False, p_err)}

    mock_cli = tmp_path / "mock-image-meta-cli"
    mock_cli.write_text(
        f"""#!{sys.executable}
import json, pathlib, sys
cmd = sys.argv[1]
ok_payload = json.dumps({{"format": "jpeg", "width": 80, "height": 50, "orientation": 6, "displayWidth": 50, "displayHeight": 80, "hasAlpha": False, "animated": False}}).encode()
def emit(cid, ok, data):
    tag = "OK" if ok else "ERR"
    sys.stdout.buffer.write(f"===CASE {{cid}} {{tag}} {{len(data)}}\\n".encode() + data + b"\\n")

if cmd == "inspect":
    raw = sys.stdin.buffer.read()
    if not raw:
        sys.stderr.write("empty\\n")
        sys.exit(1)
    sys.stdout.buffer.write(ok_payload + b"\\n")
elif cmd == "batch-inspect":
    for ln in pathlib.Path(sys.argv[2]).read_text().splitlines():
        if not ln.strip(): continue
        cid, fp = ln.split("\\t", 1)
        raw = pathlib.Path(fp).read_bytes()
        if not raw:
            emit(cid, False, b"empty")
        else:
            emit(cid, True, ok_payload)
""",
        encoding="utf-8",
    )
    mock_cli.chmod(mock_cli.stat().st_mode | stat.S_IEXEC)

    items = [("good", b"\xff\xd8\xff"), ("bad", b"")]
    for batch_mode in (False, True):
        eng = LeanImageMetaCliEngine(mock_cli, batch=batch_mode)
        res = eng.inspect_batch(items)
        assert res["good"].ok and res["good"].info is not None
        assert res["good"].info.format == "jpeg"
        assert res["good"].info.orientation == 6
        assert (res["good"].info.display_width, res["good"].info.display_height) == (50, 80)
        assert not res["bad"].ok


def test_delta_minimizer_shrinks_bad_blob() -> None:
    oracle = PillowSvgEngine()
    target = BrokenDummyEngine()
    big = b"NOT_AN_IMAGE_" * 40
    shrunk, disc = delta_minimize(big, "accept_reject", oracle, target)
    assert disc.kind == "accept_reject"
    assert len(shrunk) <= 1
    assert len(shrunk) < len(big)
