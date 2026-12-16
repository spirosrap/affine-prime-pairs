import TraceData
import LexTrace

open Gaps.Deterministic
namespace Exact
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000

def line (r : Row) : String :=
  let (j,n,e,m,v,b) := r
  s!"{j} {n} {e} {m} {(v.map showV).getD "------"} {showT b}"

-- List.toString uses opaque String.Internal.append in this release.
-- Spell out the same delimiters with the reducible String operations.
def bracket (xs : List T) : String :=
  "[" ++ String.intercalate ", " (xs.map showT) ++ "]"

def render (rows : List Row) (final : ℕ × ℕ × ℕ) (chron word : List T) : String :=
  let (n,e,m) := final
  let lines := ["round |I| |I-J| m pick b"] ++ rows.map line ++
    [s!"after 39: {n} {e} {m}",s!"chronological {bracket chron}",s!"outer-to-inner {bracket word}"]
  String.intercalate "\n" lines ++ "\n"

def literalText : String :=
  "round |I| |I-J| m pick b\n1 92 78 39 002012 111\n2 92 72 36 001010 020\n3 85 68 34 010122 012\n4 79 62 31 001102 101\n5 68 50 25 001112 202\n6 59 42 21 002101 102\n7 53 34 17 010100 102\n8 46 30 15 002121 220\n9 41 26 13 022011 000\n10 38 24 12 001011 221\n11 36 22 11 002110 110\n12 33 20 10 002110 110\n13 28 18 9 010111 020\n14 27 14 7 010101 112\n15 23 12 6 012111 202\n16 21 10 5 111102 121\n17 19 8 4 021121 112\n18 17 6 3 001112 202\n19 14 2 1 210112 102\n20 11 0 0 ------ 000\n21 9 0 0 ------ 000\n22 9 0 0 ------ 000\n23 9 0 0 ------ 000\n24 9 0 0 ------ 000\n25 9 0 0 ------ 000\n26 9 0 0 ------ 000\n27 9 0 0 ------ 000\n28 9 0 0 ------ 000\n29 9 0 0 ------ 000\n30 9 0 0 ------ 000\n31 9 0 0 ------ 000\n32 9 0 0 ------ 000\n33 9 0 0 ------ 000\n34 9 0 0 ------ 000\n35 9 0 0 ------ 000\n36 9 0 0 ------ 000\n37 9 0 0 ------ 000\n38 9 0 0 ------ 000\n39 9 0 0 ------ 000\nafter 39: 9 0 0\nchronological [000, 000, 000, 111, 020, 012, 101, 202, 102, 102, 220, 000, 221, 110, 110, 020, 112, 202, 121, 112, 202, 102, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000]\nouter-to-inner [000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 000, 102, 202, 112, 121, 202, 112, 020, 110, 110, 221, 000, 220, 102, 102, 202, 101, 012, 020, 111, 000, 000, 000]\n"

theorem literal_render :
    render literalRows (9,0,0) literalChronological literalWord = literalText := by
  decide +kernel

end Exact
