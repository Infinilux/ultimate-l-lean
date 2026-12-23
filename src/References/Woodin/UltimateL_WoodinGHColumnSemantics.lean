import UltimateL_WoodinGHColumnGap
import UltimateL_WoodinGHColumnRelation

/-! Reading the incidence test uniformly over all named columns. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {w R X Y D U A B C L P Q G H T W N F S f g a b c n i j r x y z η θ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
open Pmax
variable (np : Npair_d J w N) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (resp : GhResponses (M := M) w R L) (chart : M.IsSetFunction J G)
variable {s v k d p t e o : M.Domain}

variable {l m : M.Domain → M.Domain}
    (coord : GhCoordinates (M := M) w l m)
    (spl : ∀ x, Fn0_d w w x → GhSplit Z w x (l x) (m x))
    (read : GhAcceptedSet (M := M) w R P F Y)
    (code : GhIncidence Z w R D G Y)

include real coord spl read in
theorem gh_column_hit (name : GhReadsColumn Z w R D G Y a d) (ar : M.mem a R)
    (bf : Fn0_d w w b) (kw : M.mem k w) (bk : Rd_entry_d z k b) :
    (∃ y, Fn0_d w w y ∧ (GhRowAt Z w N z s b (l y) ∧ a = m y) ∧ GhAccept (M := M) w P F y) ↔
      GhRowHit Z w R N G s k d := by
  constructor
  · rintro ⟨y,yf,⟨⟨i,_,bi,h⟩,eq⟩,acc⟩
    obtain rfl := (fn0_function_l K bf).1.2 z k i bk bi
    have yr := (real.2 y).mpr (fn0_function_l K yf)
    have vr := (real.2 _).mpr (fn0_function_l K (coord.1.2.2 y yf))
    exact ⟨l y,vr,h,(name.2 y yr _ vr (eq.symm ▸ spl y yf)).mp ((read y).mpr ⟨yr,acc⟩)⟩
  · rintro ⟨v,vr,h,hit⟩
    obtain ⟨y,yf,p,q⟩ := coord.2.2 v a (fn0_of_function_l K ((real.2 v).mp vr))
      (fn0_of_function_l K ((real.2 a).mp ar))
    have yr := (real.2 y).mpr (fn0_function_l K yf)
    have sy : GhSplit Z w y v a := by rw [← p,← q]; exact spl y yf
    exact ⟨y,yf,⟨⟨k,kw,bk,p.symm ▸ h⟩,q.symm⟩,
      ((read y).mp ((name.2 y yr v vr sy).mpr hit)).2⟩

include real zw coord spl read code in
set_option maxHeartbeats 1800000 in
theorem gh_column_semantics :
    GhColumnGap Z w R N z l m (GhAccept (M := M) w P) F x ↔
      ∀ d, M.mem d D → ¬ GhRowPattern Z w R N G (l x) d (m x) := by
  have bit b (bf : Fn0_d w w b) k (kw : M.mem k w) (bk : Rd_entry_d z k b) :
      GhBitAt Z w N z (m x) b ↔ GhBit Z w N (m x) k := by
    refine ⟨?_,fun h => ⟨k,kw,bk,h⟩⟩
    rintro ⟨i,_,bi,h⟩
    exact ((fn0_function_l K bf).1.2 z i k bi bk) ▸ h
  constructor
  · intro gap d dd pattern
    obtain ⟨a,ar,name⟩ := code.2 d dd
    apply gap a ar
    intro b br
    have bf := fn0_of_function_l K ((real.2 b).mp br)
    obtain ⟨k,kw,bk⟩ := bf.2.1 z zw
    exact (bit b bf k kw bk).trans ((pattern k kw).trans
      (gh_column_hit Z real coord spl read name ar bf kw bk).symm)
  · intro miss a ar same
    obtain ⟨d,name⟩ := code.1 a ar
    apply miss d name.1
    intro k kw
    obtain ⟨b,bf,atb⟩ := fn0_constant_l K (A := w) kw
    have bk := (atb z k).mpr ⟨zw,rfl⟩
    exact (bit b bf k kw bk).symm.trans ((same b ((real.2 b).mpr (fn0_function_l K bf))).trans
      (gh_column_hit Z real coord spl read name ar bf kw bk))

#print axioms gh_column_hit
#print axioms gh_column_semantics
end UltimateL.Intro.RankMarker
