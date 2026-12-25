import UltimateL_WoodinIssue30RowTruth

/-!
# Issue 30: separate the actual failures of the membership test

The failure set is a ground set before any tower is chosen. A club
avoiding it suffices to build a genuine local pair, with new-real
coverage. No well-foundedness of any external membership relation
is assumed. The existence of that club is treated separately.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


/-- The failure set is obtained by Separation on P(X). -/
theorem issue30_bad_set (w X P V σ A : M.Domain) :
    ∃ S, ∀ Y, M.mem Y S ↔ Issue30Bad C w X P V σ A Y := by
  obtainₛ U,pow := ⟪𝒫(X)⟫
  obtainₛ S,sep := ⟪Y ∈ U | Issue30Bad(w,X,P,V,σ,A,Y)⟫ using I
  exact ⟨S,fun Y => (sep Y).trans ⟨And.right,fun h => ⟨(pow Y).mpr h.1,h⟩⟩⟩

/-- This closed formula needs no parameter from the original
definition of A, only the small name and the queried real. -/
def issue30Member : Formula 1 4 := .mem (.bound 3) (.bound 0)
theorem issue30Member_closed : issue30Member.FreeClosed := ⟨rfl,rfl⟩

variable {C} {n : Nat} {φ : UnarySchema n} {a ρ : Env M n}
  {w κ θ X c R P V b D σ A f L : M.Domain}

set_option maxHeartbeats 800000 in
theorem Issue30Probe.correct (h : Issue30Probe C φ a w κ θ X c R P V b D σ ρ)
    (avoid : ∀ Y, Fs_closed_d I w f Y → ¬ Issue30Bad C w X P V σ A Y) :
    Issue30Correct C w c X R P V σ w f A issue30Member h.omega := by
  intro Y cY RY H B F j cB RB P' V' G hull count closed collapse
  dsimp only
  intro hwB s a' fs _ x k v y fx ground val fn read
  let U := smdl_structure_l I (R:=RB) collapse.model.1.2.1
  let W := ZFC.models_zf_l (collapse.theory.native_l I Z h.omega)
  let L₀ := smdl_structure_l I (R:=R) h.source.1.2.1
  let WL := ZFC.models_zf_l (h.cert.native_l I Z h.omega)
  let p : U.Domain := ⟨P',(collapse.collapse.function.bound_l collapse.conditions).2⟩
  let t : U.Domain := ⟨V',(collapse.collapse.function.bound_l collapse.order).2⟩
  let u : U.Domain := ⟨w,hwB⟩
  obtain ⟨e,elem,values⟩ := collapse.embedding.project_l I Z h.omega collapse.model.1 h.source.1
  have back (z : U.Domain) (d : M.Domain) (dz : Rd_entry_d d z.val F) : (e z).val = d :=
    collapse.embedding.1.1.1.2 _ _ _ (values z) ((collapse.inverse_entries d z.val).mpr dz)
  have ep := back p P collapse.conditions
  have et := back t V collapse.order
  have ord : Cond_order_d U p t p := by
    let η : Env U 3 := ⟨fun i => [p,t,p].get i,fun _ => p⟩
    apply (cond_order_sat_l W.1 η (.bound 0) (.bound 1) (.bound 2)).mp
    apply (elem (cond_order_m (.bound 0) (.bound 1) (.bound 2)) (by simp -implicitDefEqProofs) η).mpr
    apply (cond_order_sat_l WL.1 (image_env_l e η) (.bound 0) (.bound 1) (.bound 2)).mpr
    change Cond_order_d L₀ (e p) (e t) (e p)
    apply image_cond_order_reflect_l (ZF.modelsKP WL) Z.1 Subtype.val
      (fun _ _ eq => Subtype.ext eq) (smem_full_l I h.source (v_transitive_l I h.rank))
    simpa only [ep,et] using h.order
  have gen := ((collapse.model.generic_code_l I Z.1 collapse.transitive
    (ZF.modelsKP W) p t p G).mp collapse.generic).2
  have hit := issue30_hit_truth C collapse.model collapse.transitive W p t u s G x
    ord gen k y v ground val fn read
  have actual : Issue30Hit B P' V' w G s.val x ↔ M.mem x A := by
    apply Classical.byContradiction
    intro no
    have bg := (fn_bg_read_l I Z.1 collapse.model collapse.transitive W.1 p t p u u G x).mpr
      (fn_code_of_value_l W ord gen Subtype.val k ground fn read)
    exact avoid Y closed ⟨hull.submodel.subset,count,B,F,P',V',s.val,
      ⟨collapse.transitive,collapse.collapse⟩,collapse.conditions,collapse.order,fs,
      w,G,x,h.omega,hwB,collapse.generic,fx,bg,no⟩
  exact (Formula.satisfies_mem_iff _ (.bound 3) (.bound 0)).trans (hit.symm.trans actual)

set_option maxHeartbeats 1200000 in
theorem Issue30Probe.pair {ℝ : M.Domain} (h : Issue30Probe C φ a w κ θ X c R P V b D σ ρ)
    (real : Baire_d I w ℝ) (space : Fseq_space_d I w X L)
    (ff : M.IsSetFunctionFromTo I f L X)
    (avoid : ∀ Y, Fs_closed_d I w f Y → ¬ Issue30Bad C w X P V σ A Y) :
    ∃ H Y F T S, GroundPair Z w ℝ A H Y F T S ∧ Cr_force_cover_d (M:=M) P V w Y F T S := by
  let L₀ := smdl_structure_l I (R:=R) h.source.1.2.1
  let p : L₀.Domain := ⟨P,h.px⟩
  let t : L₀.Domain := ⟨V,h.vx⟩
  let u : L₀.Domain := ⟨w,h.wx⟩
  let s : L₀.Domain := ⟨σ,h.sx⟩
  have hered := ZFC.inaccessible_hereditary_l I C h.omega h.above h.regular h.strong h.rank
  have name : Name_d L₀ p s := (smem_name_l C h.omega h.regular.isLimitOrdinal h.above
    hered h.source.1 h.source.2 p s).mpr h.code.2.2.1
  exact issue30_tree_from_correct_hulls C h.source (v_transitive_l I h.rank) u p t s u
    real h.cert h.regular h.above hered (fun _ h => h) h.px h.vx h.order
      ⟨b,h.code.2.1⟩ name space ff issue30Member_closed (h.correct avoid)

#print axioms issue30_bad_set
#print axioms Issue30Probe.correct
#print axioms Issue30Probe.pair
end UltimateL.Intro.WeakCollapse
