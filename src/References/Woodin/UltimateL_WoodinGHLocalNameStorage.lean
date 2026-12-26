import UltimateL_WoodinGHLocalMarkedChart
import UltimateL_WoodinGHReadyNativeRank
import UltimateL_WoodinGHReadyPairSupport
import UltimateL_WoodinGHNativeJensenSuccessor
import YesMetaZFC.SetTheory.InnerModel.Relative.PayoffModelMinimum

/-! Bounded data for naming a lower relative Jensen stage in a taller
one: the complete spaces of model-internal finite sequences and the exact
initial hierarchy graph already live in the taller stage. No Replacement
or Power Set is imposed on the taller stage. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z

variable {w B X S C β γ : M.Domain}

include Z in
/-- The whole ambient space of internal finite words over B, not just the
externally finite words or the words available at some unknown stage. -/
theorem gh_local_finite_word_space (hw : M.IsOmega w) (lim : M.IsLimitOrdinal β)
    (trS : M.TransitiveSet S) (lev : Ja_d S β X)
    (wX : M.mem w X) (bX : M.mem B X) :
    ∃ D, M.mem D X ∧ Fseq_space_d J w B D := by
  obtain ⟨a,aβ,A,ja,keep⟩ := gh_support_finite Z lim lev [w,B] (by simp [wX,bX])
  obtain ⟨b,suc⟩ := KP.exists_successor K a
  have bβ := gh_native_jensen_index_below Z lim aβ suc
  obtain ⟨U,ju⟩ := ja_value_exists_l S K₁ b
  have uX := ja_mem_l S K₁ bβ ju lev.2
  have step := jh_step_spec_l K₁ (ja_successor_l S K₁ ja.1 suc ja.2 ju)
  have wU := step.2.1 w (keep w (by simp))
  have bU := step.2.1 B (keep B (by simp))
  have tu := ja_transitive_l S K₁ trS ju
  let φ : Delta0UnarySchema 2 := {
    code := closedₛ Formula.existsMem (.bound 1) (fn0_m .newest (.bound 3) (.bound 1))
    delta0 := deltaₛ .existsMem _ (fn0_delta_l ..) }
  let ρ : Env M 2 := ⟨fun i => [w,B].get i,fun _ => w⟩
  obtain ⟨D,dX,filter⟩ := plain_jensen_limit_separation Z lim trS lev uX φ ρ
    (Fin.cases wX (Fin.cases bX (fun i => i.elim0)))
  have read u : φ.toUnarySchema.denote ρ u ↔ ∃ k, M.mem k w ∧ Fn0_d k B u := by
    simp only [φ,schema_eval,Formula.satisfies_existsMem_iff,fn0_sat_l Z.1]; rfl
  refine ⟨D,dX,fun u => ?_⟩
  rw [filter,read]
  constructor
  · rintro ⟨_,k,kw,fn⟩
    exact ⟨k,kw,fn0_function_l K fn⟩
  · rintro ⟨k,kw,fn⟩
    exact ⟨rd_finite_seq_mem_l Z hw step.1 (tu w wU k kw) kw
      (fn.mono_target_l J (tu B bU)),k,kw,fn0_of_function_l K fn⟩

include Z in
set_option maxHeartbeats 1600000 in
/-- Native readiness gives the actual certified recursion graph as an
*element* of X. Downstream bounded collection is not needed to form this
graph from individual earlier stages. -/
theorem gh_local_native_jensen_certificate (tx : M.TransitiveSet X)
    (sX : M.mem S X) (ready : GhReadyAt (M := M) S X sX)
    (gX : M.mem γ X) (og : M.IsOrdinal γ) (lev : Ja_d S γ C) :
    ∃ U A F, M.mem U X ∧ M.mem A X ∧ M.mem F X ∧
      Rc_cert_d ja_op_s (ja_env_l S) A F U ∧ M.mem γ A ∧ Rd_entry_d γ C F := by
  let ne : Nonempty {y // M.mem y X} := ⟨⟨S,sX⟩⟩
  let N := rt_model_l X ne
  let t : N.Domain := ⟨S,sX⟩
  let g : N.Domain := ⟨γ,gX⟩
  let ext := rt_model_ext_l Z.1 tx ne
  obtain ⟨c,hc⟩ := ready.2.1.2 t g ((gh_club_ord_abs Z tx ne g).mpr og)
  let i : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,fun a b =>
    ⟨fun h => ⟨⟨b,tx a.val a.property b h⟩,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩⟩
  have cup := ja_value_image_l i.map i.inj i.full hc
  have eq : c.val = C := ja_value_unique_l S K₁ cup lev.2
  obtain ⟨U,A,F,cert,ga,gc⟩ := (rc_value_sat_l ext ja_op_s (ja_env_l t) g c).mp hc
  let ρ : Env N 4 := ⟨fun i => [t,A,F,U].get i,fun _ => t⟩
  have code := (ja_cert_sat_l ext ρ (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mpr cert
  have moved := (rt_model_delta_l tx ne (ja_cert_delta_l (.bound 0) (.bound 1) (.bound 2) (.bound 3)) ρ).mp code
  have up : Rc_cert_d ja_op_s (ja_env_l S) A.val F.val U.val := by
    have z := (ja_cert_sat_l Z.1 (image_env_l Subtype.val ρ)
      (.bound 0) (.bound 1) (.bound 2) (.bound 3)).mp moved
    exact z
  exact ⟨U.val,A.val,F.val,U.property,A.property,F.property,up,ga,
    eq ▸ (rt_entry_l tx ne Z.1 g c F).mp gc⟩

include Z in
set_option maxHeartbeats 1300000 in
/-- The exact generator set of the flat rudimentary presentation lies in X,
and so does its ordinal-indexed chart. Unlike the ambient ZF generator
lemma, this construction uses a single native certificate and rud closure. -/
theorem gh_local_flat_generators (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S)
    (up : Ja_d S β X) (sX : M.mem S X) (ready : GhReadyAt (M := M) S X sX)
    (gX : M.mem γ X) (pos : ∃ i, M.mem i γ) (lev : Ja_d S γ C) :
    ∃ D G, M.mem D X ∧ M.mem G X ∧ Rd_closure_d D C ∧
      (∀ y, M.mem y D ↔ M.mem y S ∨ ∃ i, M.mem i γ ∧ Rd_entry_d i y G) ∧
      (∀ i y, Rd_entry_d i y G ↔ M.mem i γ ∧ Relative.Ja_value_d S i y) := by
  have tr := ja_transitive_l S K₁ trS up.2
  have rud := plain_jensen_limit_rud Z lim up
  obtain ⟨U,A,F,uX,_,fX,cert,gA,_⟩ := gh_local_native_jensen_certificate Z tr sX ready gX lev.1 lev
  obtain ⟨G,gX',r⟩ := gh_rud_restriction Z rud fX gX uX
  have rest := res0_restriction_l K cert.function r
  have law i y : Rd_entry_d i y G ↔ M.mem i γ ∧ Relative.Ja_value_d S i y := by
    constructor
    · intro h
      have p := (rest.2 i y).mp h
      exact ⟨p.1,(rc_value_sat_l Z.1 ja_op_s (ja_env_l S) i y).mpr (cert.value_l p.2)⟩
    · rintro ⟨ig,jy⟩
      obtain ⟨Y,_,iy⟩ := cert.function.2.1 i (cert.hereditary γ gA i ig)
      have jY : Relative.Ja_value_d S i Y := (rc_value_sat_l Z.1 ja_op_s (ja_env_l S) i Y).mpr (cert.value_l iy)
      have eq := ja_value_unique_l S K₁ jY jy
      exact (rest.2 i y).mpr ⟨ig,eq ▸ iy⟩
  obtain ⟨V,vX,ran⟩ := rud.exists_l K .range gX' gX' gX'
  obtain ⟨P,pX,pair⟩ := rud.exists_l K .pair sX vX sX
  obtain ⟨D,dX,un⟩ := rud.exists_l K .union pX pX pX
  have read y : M.mem y D ↔ M.mem y S ∨ ∃ i, M.mem i γ ∧ Rd_entry_d i y G := by
    rw [un y]
    constructor
    · rintro ⟨q,qp,yq⟩
      rcases (pair q).mp qp with rfl|rfl
      · exact .inl yq
      obtain ⟨i,h⟩ := (ran y).mp yq
      exact .inr ⟨i,((law i y).mp h).1,h⟩
    · rintro (ys|⟨i,_,h⟩)
      · exact ⟨S,(pair S).mpr (.inl rfl),ys⟩
      · exact ⟨V,(pair V).mpr (.inr rfl),(ran y).mpr ⟨i,h⟩⟩
  have flat y : M.mem y D ↔ M.mem y S ∨ ∃ i, M.mem i γ ∧ Relative.Ja_value_d S i y :=
    (read y).trans (or_congr_right (exists_congr fun i =>
      ⟨fun ⟨_,h⟩ => (law i y).mp h,fun h => ⟨h.1,(law i y).mpr h⟩⟩))
  exact ⟨D,G,dX,gX',ja_flat_rudimentary Z lev pos flat,read,law⟩

#print axioms gh_local_finite_word_space
#print axioms gh_local_native_jensen_certificate
#print axioms gh_local_flat_generators
end UltimateL.Intro.RankMarker
