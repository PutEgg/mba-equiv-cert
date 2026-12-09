"""Joint non-SMT certified MBA equivalence verifier package (DIRECTIVE_04 J1)."""

from __future__ import annotations

from src.joint.common import JointResult
from src.joint.dispatcher import prove_joint_pair

__all__ = ["JointResult", "prove_joint_pair"]
