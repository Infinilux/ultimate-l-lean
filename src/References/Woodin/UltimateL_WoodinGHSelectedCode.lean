import UltimateL_WoodinGHCountedQuery

/-! A real-set code for a ready layer, with the seed and its definition
quantified inside the test. The arbitrary code produced by condensation
is not assumed to be ordinal-definable. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "H" => hod_model_l Z
local_alias "W" => ZFC.models_zf_l (hod_zfc Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

def GhSelectedCode (ω R f g x E P : M.Domain) : Prop :=
  M.MemberSubset E R ∧
    (∀ a b, Rd_entry_d a b P ↔ M.mem a R ∧ M.mem b R ∧
      ∃ c, GhCodePair ω f g a b c ∧ M.mem c E) ∧
    ∃ Y F A S, Wc_map_d R P Y F ∧
      (∀ a b u v, Rd_entry_d a u F → Rd_entry_d b v F → (Rd_entry_d a b P ↔ M.mem u v)) ∧
      M.MemberSubset A R ∧ Seed (M := M) A R S ∧ DefinedOn (M := M) Y x ∧
      ∃ sy : M.mem S Y, GhReadyAt (M := M) S Y sy

include Z in
theorem gh_selected_code_exists {ω R f g x A S : M.Domain} (real : Baire_d J ω R)
    (idx : Kc_index_d J ω f g) (sub : M.MemberSubset A R)
    (seed : Seed (M := M) A R S) (all : ∀ y, La_d S y)
    (xr : M.mem x R) (od : Od_d x) :
    ∃ E P, GhSelectedCode (M := M) ω R f g x E P := by
  obtain ⟨θ,th⟩ := theta_exists Z R
  obtain ⟨_,Y,F,_,_,lev,fn,onto,law,_,sy,ready⟩ :=
    gh_select_od_limit Z real th sub seed all xr od
  have tr := ja_transitive_l S (ZF.models_kpi_l Z) seed.transitive lev.2
  obtain ⟨E,P,s,_,read,edge,wf⟩ := gh_forward_code Z real idx tr fn onto
  exact ⟨E,P,s,read,Y,F,A,S,wf,edge,sub,seed,law,sy,ready⟩

variable (d : RankCut W)
local_alias "K" => d.model W
variable (k : K.Models ZFC)
local_alias "D" => ZFC.models_zf_l k

set_option maxHeartbeats 1100000 in
/-- The possibly different code selected by a basis argument suffices
if it admits the stated two families of trees. The HC domains, their
comparison, the lower code and the new parameter are all constructed. -/
theorem gh_selected_code_descent (minimum : GhUBMinimum)
    (count : ∃ f : Nat → H.Domain, Function.Surjective f) (ult : Ultimate D)
    {w r x : K.Domain} (real : Baire_d (pairs k) w r) (xr : K.mem x r)
    {R E P : M.Domain} {f g : H.Domain} (upper : Baire_d J w.val.val R)
    (idx : Kc_index_d I w.val f g) (dc : Dc_d J w.val.val)
    (code : GhSelectedCode (M := M) w.val.val R f.val g.val x.val.val E P)
    (od : Od_d E) (trees : GhQueryTrees Z w.val R E)
    (systems : ∀ b, H.mem b r.val → GhNegativeSystems Z d w.val
      (GhColumnQuery Z w.val.val R P b.val)) :
    CodedWitness W d D w r x := by
  obtain ⟨sub,read,Y,F,A,S,wf,edge,sa,seed,law,sy,ready⟩ := code
  have lower := cut_baire_up W d D real
  let e := ghHodIncl Z
  have idx' := idx.image_l W Z e.map e.inj e.full lower.1
  obtain ⟨B,_,elem⟩ := gh_hod_hc_truth Z lower.1 upper dc sub od trees
  obtain ⟨Q,_,read'⟩ := hc_name_edges W (R := r.val) (ω := w.val) (f := f) (g := g) (E := B)
  let p := ghCountedQuery W lower idx read'
  let q := ghCountedQuery Z upper idx' read
  have c : GhHcComparison p q e := ⟨rfl,rfl,rfl,fun φ v hv => elem φ v hv⟩
  exact gh_measured_descent Z d k minimum count ult real xr c (fun _ => id) idx
    (gh_choice_of_dc Z upper.1 q.hne dc) wf edge sa seed sy ready law systems

#print axioms gh_selected_code_exists
#print axioms gh_selected_code_descent
end UltimateL.Intro.RankMarker
