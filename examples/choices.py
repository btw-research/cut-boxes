"""Show what one more unit of width buys and costs at a budget of 25."""

from corner import at_sum, optimize


def main():
    budget = 25
    print("width_sum widths cap count")
    for total in range(budget // 2 + 1):
        box = at_sum(budget, total)
        print(total, box.widths, box.cap, box.count)
    print("Best", optimize(budget))


if __name__ == "__main__":
    main()
