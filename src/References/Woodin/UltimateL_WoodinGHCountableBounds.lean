import UltimateL_WoodinGHLocalCodingDerivation

/-! A countable collection of eventual requirements below Theta has a common solution. The argument uses DC and does not assume full regularity of Theta. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded Pmax InnerModel.Relative
variable {w R θ P I F E D G U X Y W H κ η A B x y d i j Λ : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (ok : M.IsOrdinal κ)
    (small : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (bad : ¬ GhUnionClosed Z w R θ κ)

variable {f g h t u v a b c l k m n r s z V J₀ C L S T N Q o : M.Domain}
    (wk : M.mem w κ)
    (parts : ∀ i, M.mem i κ → ∀ A, GhIndexCell (M := M) R W i A → GhPresented Z w R θ A)
    (union : GhIndexUnion (M := M) R W κ A)

variable (idx : Fseq_space_d J w w I) (zero : ∀ i, ¬ M.mem i z) (zw : M.mem z w)
    (family : ∀ i, M.mem i w → ∀ E, GhIndexCell (M := M) R W i E → GhPresented Z w R θ E)

set_predicate GhListsFailures / ghListsFailures_m (R θ B i f) in M using J, Z.1 :=
  ⟪Formula.satisfies_isFunction_iff(f) ∧
    ∀ j ∈ θ, ¬ rd_entry0_sat_l(i,j,B) → ∃ x ∈ R, rd_entry0_sat_l(x,j,f)⟫

include th in
theorem gh_list_failures (eventual : ∃ b, M.mem b θ ∧
    ∀ j, M.mem j θ → M.MemberSubset b j → Rd_entry_d i j B) :
    ∃ f, GhListsFailures Z R θ B i f := by
  obtain ⟨b,bt,law⟩ := eventual
  have cover : ∃ f, M.IsSetFunction J f ∧
      ∀ j, M.mem j b → ∃ x, M.mem x R ∧ Rd_entry_d x j f := by
    by_cases ne : ∃ j, M.mem j b
    · have hit : ∃ f, M.IsSetFunctionFromTo J f R b ∧ M.IsSetSurjectiveOnto J f R b :=
        Classical.byContradiction fun no => th.2.2 b bt ⟨ne,no⟩
      obtain ⟨f,fn,onto⟩ := hit
      exact ⟨f,fn.1,onto⟩
    obtain ⟨f,ff,_⟩ := ZF.exists_constantFunction Z J (source := R) bt
    exact ⟨f,ff.1,fun j jb => (ne ⟨j,jb⟩).elim⟩
  obtain ⟨f,fn,all⟩ := cover
  refine ⟨f,fn,?_⟩
  intro j jt no
  rcases th.1.compare_eq_l Z.1 bt jt with e|bj|jb
  · exact (no (law j jt (fun _ h => e ▸ h))).elim
  · exact (no (law j jt ((th.1.mem jt).transitive.memberSubset bj))).elim
  exact all j jb

include real dc th in
set_option maxHeartbeats 1600000 in
theorem gh_countable_bound (requirements : ∀ i, M.mem i w →
    ∃ b, M.mem b θ ∧ ∀ j, M.mem j θ → M.MemberSubset b j → Rd_entry_d i j B) :
    ∃ j, M.mem j θ ∧ ∀ i, M.mem i w → Rd_entry_d i j B := by
  let φ : BinarySchema 3 := ⟨closedₛ ghListsFailures_m
    (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [R,θ,B].get i,fun _ => w⟩
  have sat i f : φ.denote ρ i f ↔ GhListsFailures Z R θ B i f := by
    simp only [φ,schema_read,ghListsFailures_sat_l Z]
    rfl
  obtain ⟨Y,F,fn,read⟩ := gh_countable_collect Z real.1 dc φ ρ (by
    intro i iw
    obtain ⟨f,p⟩ := gh_list_failures Z th (requirements i iw)
    exact ⟨f,(sat i f).mpr p⟩)
  obtain ⟨z,empty,zw⟩ := real.1.1.1
  obtainₛ S,un := ⟪R ∪ θ⟫
  obtainₛ D,_rel,get := ⟪y,j ∈ S | y ∈ R ∧ ∃ i f, rd_entry0_sat_l(z,i,y) ∧
    rd_entry0_sat_l(i,f,F) ∧ ∃ x ∈ R, GhTailPair(x,y) ∧ rd_entry0_sat_l(x,j,f)⟫ using J
  apply Classical.byContradiction
  intro miss
  apply gh_no_real_hit Z th (D := D)
  · intro j jt
    have fail : ∃ i, M.mem i w ∧ ¬ Rd_entry_d i j B :=
      Classical.byContradiction fun no => miss ⟨j,jt,fun i iw =>
        Classical.byContradiction fun m => no ⟨i,iw,m⟩⟩
    obtain ⟨i,iw,bad⟩ := fail
    obtain ⟨f,_,if'⟩ := fn.2.1 i iw
    obtain ⟨x,xr,xj⟩ := ((sat _ _).mp (read _ _ if')).2 j jt bad
    obtain ⟨y,yf,tail,zi⟩ := gh_cons Z real.1 (fn0_of_function_l K ((real.2 _).mp xr)) empty zw iw
    have yr := (real.2 _).mpr (fn0_function_l K yf)
    exact ⟨y,yr,(get _ _).mpr ⟨(un _).mpr (.inl yr),(un _).mpr (.inr jt),yr,i,f,zi,if',x,xr,tail,xj⟩⟩
  intro y j k yj yk
  obtain ⟨_,_,yr,i,f,zi,if',x,xr,tail,xj⟩ := (get _ _).mp yj
  obtain ⟨_,_,_,a,g,za,ag,u,ur,last,uk⟩ := (get _ _).mp yk
  have yf := (real.2 y).mp yr
  obtain rfl := yf.1.2 _ _ _ zi za
  obtain rfl := (fn0_function_l K fn).1.2 _ _ _ if' ag
  obtain rfl := gh_tail_eq Z real.1 (fn0_of_function_l K ((real.2 _).mp xr))
    (fn0_of_function_l K yf) (fn0_of_function_l K ((real.2 _).mp ur)) tail last
  exact ((sat _ _).mp (read _ _ if')).1.2 _ _ _ xj uk

#print axioms gh_list_failures
#print axioms gh_countable_bound
end UltimateL.Intro.RankMarker
