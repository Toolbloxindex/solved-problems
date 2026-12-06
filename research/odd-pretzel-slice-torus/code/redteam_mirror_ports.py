"""Independent signed-port check of the two oriented pretzel saddles."""

from itertools import product


def boundary(boxes):
    """Return the directed edges, each tagged with its diagram location."""
    edges = set()
    for position, (label, twists) in enumerate(boxes):
        next_label = boxes[(position + 1) % len(boxes)][0]
        assert twists % 2
        for row in ("top", "bottom"):
            other_row = "bottom" if row == "top" else "top"
            edges.add(((label, row, "left"), (label, other_row, "right"), "twist"))
            edges.add(((label, row, "right"), (next_label, row, "left"), "disk"))
    return edges


def components(edges):
    successors = {start: end for start, end, _ in edges}
    assert len(successors) == len(edges)
    assert successors.keys() == set(successors.values())
    remaining = set(successors)
    count = 0
    while remaining:
        start = next(iter(remaining))
        port = start
        while port in remaining:
            remaining.remove(port)
            port = successors[port]
        assert port == start
        count += 1
    return count


def remove_band(edges, label):
    """Cut the two band sides and join each disk's exposed pair of arcs."""
    result = {edge for edge in edges if all(port[0] != label for port in edge[:2])}
    for row in ("top", "bottom"):
        left = (label, row, "left")
        right = (label, row, "right")
        (previous,) = [start for start, end, kind in edges if end == left and kind == "disk"]
        (following,) = [end for start, end, kind in edges if start == right and kind == "disk"]
        result.add((previous, following, "disk"))
    return result


def rotate(word, gap):
    return word[gap:] + word[:gap]


def check_movie(r, word, gap):
    body = tuple(enumerate(word))
    removed = ("r", r)
    inserted = ("-r", -r)
    original_boxes = (removed,) + body
    final_boxes = body[:gap] + (inserted,) + body[gap:]
    original, middle, final = map(boundary, (original_boxes, body, final_boxes))
    assert remove_band(original, "r") == middle == remove_band(final, "-r")
    assert tuple(map(components, (original, middle, final))) == (1, 2, 1)

    # Carry the row, side and direction of each labeled port through the rotation.
    normalized = rotate(final_boxes, gap)
    mirror_twists = tuple(-twists for _, twists in original_boxes)
    assert tuple(twists for _, twists in normalized) == mirror_twists
    labels = dict(zip((label for label, _ in normalized), (label for label, _ in original_boxes)))
    transported = {
        ((labels[first[0]], *first[1:]), (labels[second[0]], *second[1:]), kind)
        for first, second, kind in final
    }
    assert transported == boundary(tuple(zip(labels.values(), mirror_twists)))


def main():
    word_count = movie_count = no_half_turn = 0
    for length in (2, 4, 6, 8):
        for word in product((-3, -1, 1, 3), repeat=length):
            negative = tuple(-x for x in word)
            gaps = [gap for gap in range(length) if rotate(word, gap) == negative]
            if not gaps:
                continue
            word_count += 1
            no_half_turn += length // 2 not in gaps
            for gap, r in product(gaps, (-7, -1, 1, 7)):
                check_movie(r, word, gap)
                movie_count += 1
    check_movie(7, (3, 5, -3, -5), 2)
    mirror = (-7, -3, -5, 3, 5)
    assert all(rotate(mirror, gap) != mirror[::-1] for gap in range(len(mirror)))
    assert no_half_turn
    print(f"{word_count} admissible words, {movie_count} movies, "
          f"{no_half_turn} words with no half-turn witness, plus the named example")


if __name__ == "__main__":
    main()
