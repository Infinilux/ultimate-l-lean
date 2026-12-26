import UBRelativeDeltaExact
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
set_option maxHeartbeats 2000000
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

/-- Literal least ordinal code of an OD[S] subset of the payoff.
The empty set is allowed as the zero of the forcing. -/
set_predicate VpCode / vpCode_m (S A q B) in M using J,Z.1 :=
  ⟪B ⊆ A ∧ ob_eval_sat_l(q,S,B) ∧ ∀ r ∈ q,¬ ob_eval_sat_l(r,S,B)⟫

theorem vp_code_exists {S A B : M.Domain} (sub : M.MemberSubset B A) (od : Ob_d S B) :
    ∃ q,VpCode Z S A q B := by
  obtain ⟨q,code⟩ := (ob_code_l J Z).mp od
  have ord : M.IsOrdinal q := code.elim (fun _ h => od_eval_ordinal_l J Z h.1)
  let φ : UnarySchema 2 := ⟨closedₛ ob_eval_m .newest (.bound 1) (.bound 2)⟩
  let ρ : Env M 2 := ⟨fun i => [S,B].get i,fun _ => S⟩
  have read r : φ.denote ρ r ↔ Ob_eval_d J r S B := by
    simp only [φ,schema_eval,ob_eval_sat_l J Z.1]
    rfl
  obtain ⟨r,_,hr,least⟩ := ZF.ordinal_min_l Z φ ρ ord ((read q).mpr code)
  exact ⟨r,sub,(read r).mp hr,fun q qr h => least q qr ((read q).mpr h)⟩

theorem vp_code_value_unique {S A q B C : M.Domain}
    (a : VpCode Z S A q B) (b : VpCode Z S A q C) : B=C :=
  ob_eval_unique_l J Z a.2.1 b.2.1

theorem vp_code_index_unique {S A q r B : M.Domain}
    (a : VpCode Z S A q B) (b : VpCode Z S A r B) : q=r := by
  have oq : M.IsOrdinal q := a.2.1.elim (fun _ h => od_eval_ordinal_l J Z h.1)
  have or : M.IsOrdinal r := b.2.1.elim (fun _ h => od_eval_ordinal_l J Z h.1)
  rcases KP.ordinal_trichotomy_l K oq or with eq|lt|gt
  · exact eq
  · exact (b.2.2 q lt a.2.1).elim
  · exact (a.2.2 r gt b.2.1).elim

theorem vp_code_ordinal {S A q B : M.Domain} (a : VpCode Z S A q B) :
    M.IsOrdinal q := a.2.1.elim (fun _ h => od_eval_ordinal_l J Z h.1)

theorem vp_code_od {S A q B : M.Domain} (a : VpCode Z S A q B) : Ob_d S B :=
  (ob_code_l J Z).mpr ⟨q,a.2.1⟩

set_predicate VpCarrier / vpCarrier_m (S A C) in M using Z :=
  ⟪∀ q,q ∈ C ↔ ∃ B,VpCode(S,A,q,B)⟫

theorem vp_carrier_exists (S A : M.Domain) : ∃ C,VpCarrier Z S A C := by
  obtainₛ P,pc := ⟪B ∈ 𝒫(A) | Ob_d(S,B)⟫
  let φ : BinarySchema 2 := ⟨closedₛ vpCode_m (.bound 2) (.bound 3) .newest (.bound 1)⟩
  let ρ : Env M 2 := ⟨fun i => [S,A].get i,fun _ => S⟩
  have read B q : φ.denote ρ B q ↔ VpCode Z S A q B := by
    simp only [φ,schema_eval,vpCode_sat_l Z]
    rfl
  obtain ⟨Y,cover⟩ := ZF.collection_exists_d Z φ ρ P (fun B bp =>
    (vp_code_exists Z ((pc B).mp bp).1 ((pc B).mp bp).2).imp fun q h => (read B q).mpr h)
  obtainₛ C,cc := ⟪q ∈ Y | ∃ B,VpCode(S,A,q,B)⟫
  refine ⟨C,fun q => (cc q).trans ⟨And.right,?_⟩⟩
  rintro ⟨B,code⟩
  have bp := (pc B).mpr ⟨code.1,vp_code_od Z code⟩
  obtain ⟨r,ry,rb⟩ := cover B bp
  have eq := vp_code_index_unique Z ((read B r).mp rb) code
  exact ⟨eq ▸ ry,B,code⟩

theorem vp_carrier_hod {S A C : M.Domain} (ad : Ob_d S A) (carrier : VpCarrier Z S A C) :
    Hb_d S C := by
  have od : Ob_d S C := by
    let φ : UnarySchema 2 := ⟨closedₛ vpCarrier_m (.bound 1) (.bound 2) .newest⟩
    let ρ : Env M 2 := ⟨fun i => [S,A].get i,fun _ => S⟩
    apply ob_closed_l Z S φ ρ (Fin.cases (ob_parameter_l Z S) (Fin.cases ad (fun i => i.elim0)))
    intro X
    have read : φ.denote ρ X ↔ VpCarrier Z S A X := by
      simp only [φ,schema_eval,vpCarrier_sat_l Z]
      rfl
    exact read.trans ⟨fun h => Z.1.eq_of_same_members X C fun q => (h q).trans (carrier q).symm,
      fun eq => eq.symm ▸ carrier⟩
  exact ha_of_members_l Z (oa_bracket_l.mpr od)
    (fun q qc => ((carrier q).mp qc).elim fun B code =>
      ha_ordinal_l Z false S (vp_code_ordinal Z code))

set_predicate VpLe / vpLe_m (S A q r) in M using Z :=
  ⟪∃ B C,VpCode(S,A,q,B) ∧ VpCode(S,A,r,C) ∧ B ⊆ C⟫
set_predicate VpOrder / vpOrder_m (S A C L) in M using Z :=
  ⟪(∀ q r,rd_entry0_sat_l(q,r,L) ↔ q ∈ C ∧ r ∈ C ∧ VpLe(S,A,q,r)) ∧
    ∀ p ∈ L,∃ q r,kpair0_sat_l(p,q,r)⟫

theorem vp_le_read {S A q r B E : M.Domain}
    (b : VpCode Z S A q B) (e : VpCode Z S A r E) :
    VpLe Z S A q r ↔ M.MemberSubset B E := by
  constructor
  · rintro ⟨B',E',bb,ee,sub⟩
    have eqB := vp_code_value_unique Z bb b
    have eqE := vp_code_value_unique Z ee e
    exact eqB ▸ eqE ▸ sub
  · exact fun h => ⟨B,E,b,e,h⟩

theorem vp_order_exists (S A C : M.Domain) : ∃ L,VpOrder Z S A C L := by
  obtainₛ L,rel,law := ⟪q,r ∈ C | VpLe(S,A,q,r)⟫ using J
  exact ⟨L,law,rel.1⟩

theorem vp_order_hod {S A C L : M.Domain} (ad : Ob_d S A)
    (carrier : VpCarrier Z S A C) (law : VpOrder Z S A C L) :
    Hb_d S L := by
  have od : Ob_d S L := by
    let φ : UnarySchema 3 := ⟨closedₛ vpOrder_m (.bound 1) (.bound 2) (.bound 3) .newest⟩
    let ρ : Env M 3 := ⟨fun i => [S,A,C].get i,fun _ => S⟩
    have co : Ob_d S C := oa_bracket_l.mp (ha_oa_l (vp_carrier_hod Z ad carrier))
    apply ob_closed_l Z S φ ρ (Fin.cases (ob_parameter_l Z S)
      (Fin.cases ad (Fin.cases co (fun i => i.elim0))))
    intro X
    have read : φ.denote ρ X ↔ VpOrder Z S A C X := by
      simp only [φ,schema_eval,vpOrder_sat_l Z Z.1]
      rfl
    constructor
    · intro hx
      have lx := (read.mp hx)
      apply Z.1.eq_of_same_members
      intro p
      constructor
      · intro pX
        obtain ⟨q,r,pair⟩ := lx.2 p pX
        have edge := (law.1 q r).mpr ((lx.1 q r).mp ⟨p,pair,pX⟩)
        obtain ⟨u,pu,uL⟩ := edge
        exact kpair_unique_l M Z.1 pair pu ▸ uL
      · intro pL
        obtain ⟨q,r,pair⟩ := law.2 p pL
        have edge := (lx.1 q r).mpr ((law.1 q r).mp ⟨p,pair,pL⟩)
        obtain ⟨u,pu,uX⟩ := edge
        exact kpair_unique_l M Z.1 pair pu ▸ uX
    · rintro rfl
      exact read.mpr law
  apply ha_of_members_l Z (oa_bracket_l.mpr od)
  intro p pL
  obtain ⟨q,r,pair⟩ := law.2 p pL
  obtain ⟨qc,rc,_⟩ := (law.1 q r).mp ⟨p,pair,pL⟩
  have oq := ((carrier q).mp qc).elim fun B code => vp_code_ordinal Z code
  have or := ((carrier r).mp rc).elim fun B code => vp_code_ordinal Z code
  exact ha_kpair_l Z (ha_ordinal_l Z false S oq) (ha_ordinal_l Z false S or) pair

#print axioms vp_carrier_hod
#print axioms vp_order_hod
end UltimateL.HODSeat.RelativeDegree.Vopenka
