import UltimateL_WoodinGHLarsonSliceNoSecond

/-! The exact win gate also requires that the restriction to the played
addresses is itself a generic code. Soundness alone is kept separate. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhLarsonInSlice / ghLarsonInSlice_m (P Y p) in M :=
  ⟪p ∈ P ∧ p ∈ Y⟫

set_predicate GhLarsonSliceForces / ghLarsonSliceForces_m (P Q τ Y p n m) in M :=
  ⟪∀ q, GhLarsonInSlice(P,Y,q) → rd_entry0_sat_l(q,p,Q) →
      ∃ r, GhLarsonInSlice(P,Y,r) ∧ rd_entry0_sat_l(r,q,Q) ∧ GhLarsonNamePair(τ,r,n,m)⟫

set_predicate GhLarsonRestrictedValid / ghLarsonRestrictedValid_m (w P Q B τ Y) in M :=
  ⟪(∃ p, GhLarsonInSlice(P,Y,p)) ∧
    (∀ p, GhLarsonInSlice(P,Y,p) → rd_entry0_sat_l(p,p,Q)) ∧
    (∀ p q, GhLarsonInSlice(P,Y,p) → GhLarsonInSlice(P,Y,q) →
      rd_entry0_sat_l(p,q,Q) → rd_entry0_sat_l(q,p,Q) → Formula.satisfies_extensionalEq_iff_eq(p,q)) ∧
    (∀ p q r, GhLarsonInSlice(P,Y,p) → GhLarsonInSlice(P,Y,q) → GhLarsonInSlice(P,Y,r) →
      rd_entry0_sat_l(p,q,Q) → rd_entry0_sat_l(q,r,Q) → rd_entry0_sat_l(p,r,Q)) ∧
    (∀ i ∈ Y, ∀ C, rd_entry0_sat_l(i,C,B) →
      (∀ p ∈ C, p ∈ Y → p ∈ P) ∧
      (∀ p, GhLarsonInSlice(P,Y,p) → ∃ q, GhLarsonInSlice(P,Y,q) ∧ q ∈ C ∧ rd_entry0_sat_l(q,p,Q)) ∧
      (∀ p ∈ C, GhLarsonInSlice(P,Y,p) → ∀ q, GhLarsonInSlice(P,Y,q) → rd_entry0_sat_l(q,p,Q) → q ∈ C)) ∧
    (∀ p, GhLarsonInSlice(P,Y,p) → ∀ n m, GhLarsonNamePair(τ,p,n,m) → n ∈ w ∧ m ∈ w) ∧
    (∀ p, GhLarsonInSlice(P,Y,p) → ∀ n m v,
      GhLarsonNamePair(τ,p,n,m) → GhLarsonNamePair(τ,p,n,v) → Formula.satisfies_extensionalEq_iff_eq(m,v)) ∧
    (∀ p q, GhLarsonInSlice(P,Y,p) → GhLarsonInSlice(P,Y,q) →
      rd_entry0_sat_l(q,p,Q) → ∀ n m, GhLarsonNamePair(τ,p,n,m) → GhLarsonNamePair(τ,q,n,m)) ∧
    (∀ n ∈ w, ∀ m ∈ w, ∀ p, GhLarsonInSlice(P,Y,p) →
      (GhLarsonNamePair(τ,p,n,m) ↔ GhLarsonSliceForces(P,Q,τ,Y,p,n,m))) ∧
    ∀ n ∈ w, ∃ i ∈ Y, ∃ C, rd_entry0_sat_l(i,C,B) ∧
      ∀ p, GhLarsonInSlice(P,Y,p) → (p ∈ C ↔ ∃ m ∈ w, GhLarsonNamePair(τ,p,n,m))⟫

set_predicate GhLarsonExactRun / ghLarsonExactRun_m (w P Q B τ E y) in M :=
  ⟪(∀ Y, GhLarsonRunRange(y,Y) → GhLarsonRestrictedValid(w,P,Q,B,τ,Y)) ∧
    GhLarsonSoundRun(w,P,Q,B,τ,E,y)⟫

include Z in
theorem gh_larson_exact_payoff_exists (w P Q B τ E Runs : M.Domain) :
    ∃ W, ∀ y, M.mem y W ↔ M.mem y Runs ∧ GhLarsonExactRun w P Q B τ E y := by
  obtainₛ W,ww := ⟪y ∈ Runs | GhLarsonExactRun(w,P,Q,B,τ,E,y)⟫
  exact ⟨W,ww⟩

include Z in
theorem gh_larson_no_second_of_valid_closed_ranges
    {w D H O Runs P Q B τ E W : M.Domain}
    (hw : M.IsOmega w) (turns : M.MemberSubset O w)
    (runs : M.IsFunctionSpace J Runs w D)
    (Wspec : ∀ y, M.mem y W ↔ M.mem y Runs ∧ GhLarsonExactRun w P Q B τ E y)
    (slices : ∀ σ, Fn0_d H D σ → ∃ X Hx en,
      M.MemberSubset X D ∧ Fseq_space_d J w X Hx ∧ M.MemberSubset Hx H ∧
      M.IsSetFunctionFromTo J en O X ∧ M.IsSetSurjectiveOnto J en O X ∧
      (∀ h, M.mem h Hx → ∀ p, Rd_entry_d h p σ → M.mem p X) ∧
      GhLarsonRestrictedValid w P Q B τ X ∧
      ∀ G x, Fn0_d w w x → GhLarsonFilterOn P Q B X G →
        GhLarsonValueOn w τ G x → M.mem x E) :
    ¬ ∃ σ, GhOrdinalWin (M:=M) false w D H O Runs W σ := by
  rintro ⟨σ,sf,win⟩
  obtain ⟨X,Hx,en,xD,words,hH,ef,onto,closed,valid,sound⟩ := slices σ sf
  obtain ⟨y,yf,_,off,range⟩ := gh_larson_closed_range_play Z hw words hH turns ef onto
    (fn0_function_l K sf) closed
  have yD : M.IsSetFunctionFromTo J y w D := by
    refine ⟨yf.1,yf.2.1,?_⟩
    intro n nw
    obtain ⟨p,px,np⟩ := yf.2.2 n nw
    exact ⟨p,xD p px,np⟩
  have yR := (runs y).mpr yD
  have follows : GhOrdinalPlay (M:=M) false w D H O σ y := by
    intro n nw no h _ hf sub a _ na
    exact off n nw no h ((ds_restrict_iff_l J (fn0_function_l K hf) yD.1).mpr sub) a na
  have same Y (hy : GhLarsonRunRange y Y) : Y = X := by
    apply Z.1.eq_of_same_members Y X
    intro p
    exact (hy p).trans ⟨fun ⟨i,ip⟩ => (range p).mp
      ⟨i,(yf.2.1 i).mpr ⟨p,ip⟩,ip⟩,
      fun px => let ⟨i,_,ip⟩ := (range p).mpr px; ⟨i,ip⟩⟩
  have yes : GhLarsonExactRun w P Q B τ E y :=
    ⟨fun Y hy => (same Y hy).symm ▸ valid,
      fun Y F v hy vf gf nm => sound F v vf (same Y hy ▸ gf) nm⟩
  exact win y yR follows ((Wspec y).mpr ⟨yR,yes⟩)

#print axioms gh_larson_exact_payoff_exists
#print axioms gh_larson_no_second_of_valid_closed_ranges
end UltimateL.Intro.RankMarker
