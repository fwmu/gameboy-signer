"""Runs test_web.mjs, so that CI starts every test the same way."""
import subprocess

subprocess.run(["node", "test/test_web.mjs"], check=True)
subprocess.run(["node", "test/test_notme.mjs"], check=True)
