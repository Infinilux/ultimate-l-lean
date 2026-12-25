import UltimateL_WoodinIssue30RowFormula

/-!
# Issue 30: exact membership, not an arbitrary representative

A name selected from a row of σ has to evaluate to the very same
real y. Recovering a function with the right old edges is enough,
because full ground checks exhaust both coordinates of y.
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


section
variable {c X R : M.Domain} (source : Smem_d I c X R) (trans : M.TransitiveSet X)
local_alias "N" => smdl_structure_l I (R:=R) (And.left (And.right (And.left source)))
include trans

set_option maxHeartbeats 500000 in
theorem issue30_hit_truth (native : (N).Models ZF)
    (P V w σ : (N).Domain) (G x : M.Domain)
    (ord : Cond_order_d N P V P)
    (gen : Generic_d N P V P (fun p => M.mem p.val G)) :
    let g := fun p : (N).Domain => M.mem p.val G
    let E := extension_l N native P V P g
    ∀ (j : (N).Domain → E.Domain) (y v : E.Domain),
      (∀ a, Gval_d N P V P g a (j a)) → Qval_d N P V P g σ v →
      Fn0_d (j w) (j w) y → Fn_read_d (M:=M) Subtype.val j y x →
      (Issue30Hit X P.val V.val w.val G σ.val x ↔ E.mem y v) := by
  intro g E j y v ground val fn read
  have inj : Function.Injective (Subtype.val : (N).Domain → M.Domain) := fun _ _ e => Subtype.ext e
  apply (issue30_hit_read C source trans native P V w σ G x).trans
  constructor
  · rintro ⟨b,p,t,u,s,bG,pG,⟨r,rG,sr⟩,⟨ct,cu,typed⟩,graph⟩
    obtain ⟨k,kc,kf,_⟩ := check_map_l ord native gen bG
    have eq : k = j := funext fun a => (gval_check_map_l ord native gen bG k kc a (j a)).mp (ground a)
    subst k
    obtain ⟨z,zval⟩ := name_value_l (R:=V) (z:=P) (U:=g) typed.2.2.1
    have fnz := fn0_of_function_l (ZF.modelsKP (preserves_zf_l ord native gen))
      (fn_name_val_l ord native gen typed pG (kc w t ct) (kc w u cu) zval)
    have rz : Fn_read_d (M:=M) Subtype.val j z x := fun i d => (graph i d).trans
      (exists_congr fun a => exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ =>
        nentry_truth_l native ord gen bG zval j kc a c)
    have yz := Fn_read_d.value_unique_l (preserves_zf_l ord native gen).1 inj kf fn fnz read rz
    exact (qval_mem_l ord native gen val).mpr ⟨s,r,sr,rG,yz.symm ▸ zval⟩
  · intro yv
    obtain ⟨s,r,sr,rG,sy⟩ := (qval_mem_l ord native gen val).mp yv
    obtain ⟨p,t,u,pG,ct,cu,typed⟩ := fn_name_of_value_l native ord gen rG j ground sy fn
    obtain ⟨k,kc,_,_⟩ := check_map_l ord native gen rG
    have eq : k = j := funext fun a => (gval_check_map_l ord native gen rG k kc a (j a)).mp (ground a)
    subst k
    refine ⟨r,p,t,u,s,rG,pG,⟨r,rG,sr⟩,⟨ct,cu,typed⟩,fun i d => ?_⟩
    exact (read i d).trans
      (exists_congr fun a => exists_congr fun c => and_congr_right fun _ => and_congr_right fun _ =>
        (nentry_truth_l native ord gen rG sy j kc a c).symm)
end

/-- The only way for a particular collapsed membership test to
disagree with the actual set. All quantifiers are internal. -/
set_predicate Issue30Mismatch / issue30Mismatch_m (B P V σ A) in M using (Extensional M)
    satisfies issue30Mismatch_sat_l :=
  ⟪∃ w G x, Formula.satisfies_isOmega_iff(w) ∧ w ∈ B ∧ gset_sat_l(P,V,P,B,G) ∧
    fn0_sat_l(w,w,x) ∧ fn_bg_sat_l(B,P,V,P,w,w,G,x) ∧
    ¬ (Issue30Hit(B,P,V,w,G,σ,x) ↔ x ∈ A)⟫

set_predicate Issue30Bad / issue30Bad_m (w X P V σ A Y) in M using I, Z.1
    satisfies issue30Bad_sat_l :=
  ⟪Y ⊆ X ∧ Formula.satisfies_cardinalLessOrEqual_iff(Y,w) ∧ ∃ B F p t s,
    cr_shell_iso_sat_l(Y,B,F) ∧ rd_entry0_sat_l(P,p,F) ∧ rd_entry0_sat_l(V,t,F) ∧
    rd_entry0_sat_l(σ,s,F) ∧ Issue30Mismatch(B,p,t,s,A)⟫

#print axioms issue30_hit_truth
end UltimateL.Intro.WeakCollapse
