import UltimateL_WoodinSteelSharpTraceGlue
/-! Assemble the unique inner-function windows to the actual transitive class inside the outer model. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (ι : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)
variable {S : M.Domain} (rangeS : ∀ y, La_d (M:=M) S y ↔ ∃ x, ι.map x=y)
variable {κ : N.Domain} {U : M.Domain} (ultra : Maximal_d (ℳ:=M) (ι.map κ) U)
local_alias "u" => trace_filter W Z ι ultra
local_alias "P" => nu_pred_structure_l J u W

include rangeS in
theorem trace_collapse (ext : Extensional (P)) {w : M.Domain}
    (hw : M.IsOmega w) (wk : M.mem w (ι.map κ)) (dc : Dc_d I w)
    (cc : Ed_complete_d (ι.map κ) (ι.map κ) U) :
    ∃ v : FullMap (P) M, ∀ s : Nu_rep_m J κ,
      TraceValue (M:=M) S (ι.map κ) U (ι.map s.graph) (v.map (nu_pred_class_l J u s)) := by
  have get (p : (P).Domain) : ∃ x, ∀ s : Nu_rep_m J κ, nu_pred_class_l J u s = p →
      TraceValue (M:=M) S (ι.map κ) U (ι.map s.graph) x := by
    obtain ⟨s,rfl⟩ := Quotient.exists_rep p
    obtain ⟨x,hx⟩ := value_exists W Z ι rangeS ultra hw wk dc cc s
    refine ⟨x,fun t eq => ?_⟩
    obtain ⟨y,hy⟩ := value_exists W Z ι rangeS ultra hw wk dc cc t
    exact (value_compare W Z ι ultra (value_correct W Z ι rangeS ultra ext y) hy hx).mp eq ▸ hy
  let f (p : (P).Domain) := Classical.choose (get p)
  have val (s : Nu_rep_m J κ) : TraceValue (M:=M) S (ι.map κ) U (ι.map s.graph) (f (nu_pred_class_l J u s)) :=
    Classical.choose_spec (get _) s rfl
  have inj : Function.Injective f := by
    intro p q eq
    obtain ⟨s,rfl⟩ := Quotient.exists_rep p
    obtain ⟨t,rfl⟩ := Quotient.exists_rep q
    exact (value_compare W Z ι ultra (value_correct W Z ι rangeS ultra ext _) (val s) (val t)).mpr eq
  refine ⟨⟨f,inj,?_⟩,val⟩
  intro p y
  obtain ⟨s,rfl⟩ := Quotient.exists_rep p
  constructor
  · intro h
    obtain ⟨t,v,m⟩ := value_down W Z ι rangeS ultra (val s) h
    exact ⟨_,m,(value_compare W Z ι ultra (value_correct W Z ι rangeS ultra ext _) (val t) v).mp rfl⟩
  · rintro ⟨q,m,rfl⟩
    obtain ⟨t,eq,z,h,v⟩ := value_up W Z ι rangeS ultra (val s) m
    subst q
    exact ((value_compare W Z ι ultra (value_correct W Z ι rangeS ultra ext _) v (val t)).mp rfl) ▸ h

#print axioms trace_collapse
end UltimateL.Intro.RankMarker.SteelCaseTwo
