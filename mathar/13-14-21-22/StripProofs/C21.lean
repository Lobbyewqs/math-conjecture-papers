import StripProofs.Certificate

/-! Exactly one four-tile meeting with 2-by-3 bricks (Mathar, equation 47). -/
namespace StripProofs

def denominator21 : List Int := square [1,0,0,0,0,-1]
def numerator21 : List Int := shiftPoly 4 (mulPoly (square [1,1]) (square [1,-1,1]))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem conjecture21 : SeriesIdentity .bricks 1 denominator21 numerator21 := by
  change SeriesIdentity .bricks 1 [1,0,0,0,0,-2,0,0,0,0,1] [0,0,0,0,1,0,0,2,0,0,1]
  apply certify .bricks 1 11 _ _ (by decide) (by decide)
  · decide
  · intro s
    cases s <;> decide

theorem conjecture21_unique : UniqueExpansion .bricks 1 denominator21 numerator21 :=
  conjecture21.uniqueExpansion (by decide)

end StripProofs
