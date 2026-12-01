"""Native compiler, stepping and receiver-policy replay for resident machines."""
from .word_worker import WordWorker


class CheckedResidentMachine(WordWorker):
    """Use exchange(words) for one complete command. An empty reply rejects it."""

    def __init__(self, executable=None):
        super().__init__("interactionResidentWorker", "INTERACTION_RESIDENT_WORKER",
                         [18, 1], executable)
