import UltimateL_WoodinGHAlternativeOriginalGraph

/-! Replace even the assumed local root by a definition over the full seed
model. No original graph, chosen low layer, naming surjection, original positive
graph inside the seed, or extra global singleton axiom is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z in
private theorem fullPointOD {x : M.Domain} (φ : Formula 1 2) (cl : φ.FreeClosed)
    (d : Formula.satisfies (⟨fun _ => x,fun _ => x⟩ : Env M 1) (gh_raw_od_m φ)) : Od_d (M:=M) x := by
  obtain ⟨q,ord,law⟩ := (gh_raw_od_model_truth M x φ cl).mp d
  let ρ : Env M 1 := ⟨fun _ => q, fun _ => q⟩
  have oq : M.IsOrdinal q := (KP.ord0_sat_l K ρ .newest).mp ord
  let χ : UnarySchema 1 := ⟨Definitional.ClosedFormula.of_open φ cl⟩
  apply od_of_unique_l Z χ ρ (fun _ => oq)
  intro y
  simp only [χ,schema_eval,Definitional.ClosedFormula.erase_of_open]
  let σ : Env M 2 := ⟨Fin.cases y (fun _ => q),fun _ => q⟩
  have eq : (ρ.push y).bound=σ.bound := funext (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))
  apply (Formula.closed_env_l φ cl eq).trans
  exact (law y).trans ⟨Z.1.eq_of_same_members y x,fun h => h ▸ fun _ => Iff.rfl⟩

private theorem recodeSelf {w R B S x f g : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (br : M.MemberSubset B R)
    (t : Seed (M:=M) B R S) (all : ∀ z, La_d S z) (xr : M.mem x R) (idx : Kc_index_d J w f g)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (defines : Formula.satisfies (⟨fun _ => x,fun _ => x⟩ : Env M 1) (gh_raw_od_m φ)) :
    ∃ E, M.MemberSubset E R ∧ Rt_truth_d E R (ghTraceReal φ cl) (fun i => [x,f,g].get i) := by
  obtain ⟨θ,tt⟩ := theta_exists Z R
  obtain ⟨_,T,G,_,_,lev,fn,onto,_,_,⟨st,jr⟩,hx,agree⟩ :=
    gh_select_od_limit_test Z real tt br t all xr (fullPointOD Z φ cl defines) (gh_raw_od_m φ) (gh_raw_od_closed φ cl)
  exact gh_alternative_from_local_root Z real dc idx xr br t
    (ja_transitive_l S (ZF.models_kpi_l Z) t.transitive lev.2) fn onto st jr φ cl ⟨hx,agree.mpr defines⟩

set_option maxHeartbeats 1600000 in
theorem gh_named_original_root_of_seed_point {w R θ B S x f g : M.Domain}
    (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ) (br : M.MemberSubset B R)
    (t : Seed (M:=M) B R S) (xr : M.mem x R) (idx : Kc_index_d J w f g)
    (φ : Formula 1 2) (cl : φ.FreeClosed)
    (defines : ∃ y : (relativeModel Z S).Domain, y.val=x ∧
      Formula.satisfies (⟨fun _ => y,fun _ => y⟩ : Env (relativeModel Z S) 1) (gh_raw_od_m φ)) :
    GhNamedOriginalRoot Z R θ S x φ := by
  let L := relativeModel Z S
  let W := la_model_zf_l S Z t.transitive
  let j := la_inner_l Z t.transitive
  let e : FullMap L M := ⟨Subtype.val,j.inj,j.full⟩
  let r := t.real Z
  let b : L.Domain := ⟨B,t.contains_left Z⟩
  obtain ⟨x',rfl,raw⟩ := defines
  obtain ⟨v,hv⟩ := Wadge.reflect_reals Z W j (r:=r) real
  obtain rfl : w=e.map v := real.1.eq_l Z.1 (image_omega_kp_l e.map e.inj e.full W K hv.1)
  obtain ⟨f',g',ii⟩ := kc_index_exists_l W hv.1
  obtain ⟨rfl,rfl⟩ := gh_index_unique Z idx (ii.image_l W Z e.map e.inj e.full hv.1)
  obtain ⟨s,ss⟩ := seed_exists W b r
  have ei : s = (⟨S,la_seed_l S (ZF.models_kpi_l Z)⟩ : L.Domain) := Subtype.ext ((ss.image Z W j).unique Z t)
  have all : ∀ z : L.Domain, La_d s z := by
    rw [ei]
    exact la_model_all_l Z t.transitive
  obtain ⟨D,dr,yes⟩ := recodeSelf W hv (gh_relative_dc_of_dc Z real dc br t v hv.1)
    (show L.MemberSubset b r from fun z h => br z.val h) ss all (show L.mem x' r from xr) ii φ cl raw
  let args : Fin 3 → L.Domain := fun i => [x',f',g'].get i
  have eqv : e.map ∘ args = (fun i => [e.map x',e.map f',e.map g'].get i) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
  have imm := rt_truth_of_full_real_set e (A:=D) (R:=r) (ghTraceReal φ cl) args
  rw [eqv] at imm
  exact gh_actual_named_original_root Z real dc th br t xr idx
    ((image_subset_iff_l e.map e.inj e.full).mpr dr) D.property φ cl (imm.mp yes)

#print axioms gh_named_original_root_of_seed_point
end UltimateL.Intro.RankMarker
