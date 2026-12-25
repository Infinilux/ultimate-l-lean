import UltimateL_WoodinIssue30Agenda
/-!
# Directed meeting of a countable family indexed in M

The sequence uses the actual omega of M, including when M is not
externally well-founded.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open Steel67 FiniteShell Relative
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k


variable {C} {Φ : List Lr_formula} {D : Collapses C w X Y Φ} {R : List Request} {ψ : Rt_form_m 4}


theorem countable_select (C : M.Models ZFC) (hw : M.IsOmega w)
    {Q S T U f : M.Domain} (ord : Cond_order_d M Q S Q)
    (count : M.CardinalLessOrEqual I T w) (inh : ∃ t, M.mem t T) (start : ∃ p, M.mem p Q)
    (fn : M.IsSetFunctionFromTo I f T U)
    (dense : ∀ t E, Entry_d M t E f → Dense_set_d M Q S Q E) :
    ∃ H, M.MemberSubset H Q ∧ (∃ p, M.mem p H) ∧
      (∀ p q, M.mem p H → M.mem q H → ∃ r, M.mem r H ∧ Entry_d M r p S ∧ Entry_d M r q S) ∧
      ∀ t E, Entry_d M t E f → ∃ p, M.mem p H ∧ M.mem p E := by
  obtain ⟨t₀,in₀⟩ := inh
  obtain ⟨p₀,hp₀⟩ := start
  obtain ⟨k₀,ik⟩ := count
  obtain ⟨u,fu,onto⟩ := ZF.injection_retract_l I Z ik (fun _ h => h) in₀
  obtainₛ e,fe,comp := ⟪f ∘ u⟫ via fu, fn
  obtain ⟨s,fs,_,step⟩ := countable_run_l Z ord hw (ZFC.dc_l I C hw) fe hp₀
  obtainₛ D₀,empty := ⟪∅[M]⟫
  obtain ⟨H,mem,filter,_⟩ := sequence_filter_l Z ord hw (D:=D₀) fs
    (fun i j p q succ ip jq => (step i j p q succ ip jq).1) (fun a h => (empty a h).elim)
  refine ⟨H,fun p h => (filter.proper p h).1,filter.inhabited,filter.directed,?_⟩
  intro t E te
  obtain ⟨i,iw,ti⟩ := ik.1.2.2 t (fn.input_mem_of_pairMember te)
  have ie : Entry_d M i E e := (comp i E).mpr ⟨iw,t,onto _ _ ti,te⟩
  obtain ⟨j,succ,jw⟩ := hw.1.2 i iw
  obtain ⟨p,_,ip⟩ := fs.2.2 i iw
  obtain ⟨q,hq,jq⟩ := fs.2.2 j jw
  exact ⟨q,(mem q).mpr ⟨hq,j,q,jq,ord.refl _ hq⟩,
    (step i j p q succ ip jq).2 E ie (dense _ _ te)⟩

#print axioms countable_select
end UltimateL.Intro.WeakCollapse.Steel66
