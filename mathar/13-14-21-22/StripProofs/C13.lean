import StripProofs.Certificate

/-! Exactly three four-tile meetings with 1-by-4 bars (Mathar, equation 37). -/
namespace StripProofs

def denominator13 : List Int := mulPoly (square [1,-1,1]) (square [1,0,-1,-1])
def numerator13 : List Int := shiftPoly 8 [1]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem conjecture13 : SeriesIdentity .bars 3 denominator13 numerator13 := by
  change SeriesIdentity .bars 3 [1,-2,1,0,0,-2,2,0,0,0,1] [0,0,0,0,0,0,0,0,1]
  apply certify .bars 3 10 _ _ (by decide) (by decide)
  · decide
  · intro s
    cases s <;> decide

theorem conjecture13_unique : UniqueExpansion .bars 3 denominator13 numerator13 :=
  conjecture13.uniqueExpansion (by decide)

end StripProofs
