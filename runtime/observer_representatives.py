"""Representative endpoint choices for missing consumer readings."""


def missing(readings, covered):
    """Group authorized positions by each reading still absent from the branch."""
    covered_positions = set(covered)
    covered_readings = set()
    positions = {}
    for position, reading in readings:
        positions.setdefault(reading, []).append(position)
        if position in covered_positions:
            covered_readings.add(reading)
    return [
        {"reading": reading, "positions": choices}
        for reading, choices in positions.items()
        if reading not in covered_readings
    ]
