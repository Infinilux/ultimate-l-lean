import UltimateL_WoodinIssue30HullSound
import UltimateL_WoodinIssue30CanonicalCollapse

/-!
# Issue 30: construct one local pair from correct hulls

Choose a fresh Skolem system and reserve a tautological slot for the
specified club function. Generate the elementary-hull, filter, name,
and both signed trees, including all of their coordinate maps. The
old signs follow from generic correctness on the actual collapsed
hulls. Coverage is a forcing assertion for the original probe (new
reals included), not a family of assertions about ground reals.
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

set_option maxHeartbeats 4500000 in
theorem issue30_tree_from_correct_hulls
    {κ H c X R ℝ target f L₀ : M.Domain}
    (source : Smem_d I c X R) (trans : M.TransitiveSet X)
    (ω P V σ a₀ : (smdl_structure_l I (R:=R) source.1.2.1).Domain)
    (real : Baire_d I ω.val ℝ) (cert : Zc_model_d I ω.val c X R)
    (reg : M.IsRegularCardinal I κ) (above : M.mem ω.val κ)
    (hered : H_d I κ H) (contains : M.MemberSubset H X)
    (pH : M.mem P.val H) (vH : M.mem V.val H)
    (ord : Cond_order_d M P.val V.val P.val) (ne : ∃ p, M.mem p P.val)
    (name : Name_d (smdl_structure_l I (R:=R) source.1.2.1) P σ)
    (inputs : Fseq_space_d I ω.val X L₀)
    (ff : M.IsSetFunctionFromTo I f L₀ X)
    {φ : Formula 1 4} (hc : φ.FreeClosed)
    (correct : Issue30Correct C ω.val c X R P.val V.val σ.val a₀.val f target φ real.1) :
    ∃ H' Y' F' T' S', GroundPair Z ω.val ℝ target H' Y' F' T' S' ∧
      Cr_force_cover_d (M:=M) P.val V.val ω.val Y' F' T' S' := by
  have hw := real.1
  let N := smdl_structure_l I (R:=R) source.1.2.1
  let native := ZFC.models_zf_l (cert.native_l I Z hw)
  have ni : Function.Injective (Subtype.val : N.Domain → M.Domain) := fun _ _ eq => Subtype.ext eq
  have O : Cond_order_d N P V P :=
    image_cond_order_reflect_l (ZF.modelsKP native) Z.1 Subtype.val ni (smem_full_l I source trans) ord
  obtain ⟨u,S,L,T,E,K₀,sk⟩ := ssk_exists_l I C hw c ⟨ω.val,ω.property⟩
  have eq := Z.1.eq_of_same_members L₀ L (fun t => (inputs t).trans (sk.params t).symm)
  subst L₀
  obtain ⟨K,tag,sk',tagT,operation⟩ := Ssk_d.reserve_l C hw source.1 sk ff
  obtain ⟨Ws,D,J,Ys,ds,hs,Fs,As,sh⟩ := Ssk_d.tree_l Z hw source.1 sk'
  obtain ⟨Zg,Yg,dg,hg,lg,rg,Fg,Ag,gn⟩ := gn_tree_exists_l Z hw X P.val V.val
  obtainₛ base, fb, _ := ⟪ω.val ↦ ω.val⟫ using I via ω.property
  let signed := fun b : Bool => if b then φ else Definitional.Formula.neg φ
  have closed (b : Bool) : (signed b).FreeClosed := by cases b <;> exact hc
  obtain ⟨C₀,params,_,σC,aC,_,Z₀,W,Y,a,b,c',d',l,r,F,A,joint,
    de,df,Zn,Wn,Hn,an,bn,cn,dn,ln,rn,Yn,dx,dh,Fn,An,link,positive,negative,pos,neg⟩ :=
      qs_context_l Z closed hw sh gn P.property V.property ω.property σ.property a₀.property
        (fn0_of_function_l (ZF.modelsKP Z) fb)
  let ρ : Env M 62 := ⟨fun i => [
      ω.val,c,X,R,κ,H,P.val,V.val,σ.val,a₀.val,
      u,S,L,T,E,K,Ws,D,J,Ys,ds,hs,Fs,As,
      Zg,Yg,dg,hg,lg,rg,Fg,Ag,C₀,Z₀,W,Y,a,b,c',d',l,r,F,A,
      de,df,Zn,Wn,Hn,an,bn,cn,dn,ln,rn,Yn,dx,dh,Fn,An,positive,negative].get i,fun _ => X⟩
  obtain ⟨p,hp⟩ := ne
  have nz : p ≠ P.val := fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P.val (eq ▸ hp)
  have raw : Formula.satisfies ρ issue30Base_m := by
    apply (issue30Base_sat_l Z ρ).mpr
    exact ⟨hw,source,trans,cert,ω.property,a₀.property,
      (issue30_source_name_iff I source trans native.1 P σ).mpr name,σ.property,
      above,reg,hered,contains,pH,vH,ord,⟨p,hp,nz⟩,
      sh,gn,joint,link.tree,link.projections,params⟩
  have input : Formula.satisfies ρ (issue30Input φ) :=
    (Formula.satisfies_conj_iff ..).mpr ⟨raw,(Formula.satisfies_conj_iff ..).mpr
      ⟨(issue30Root_sat Z hc ρ 60 link.tree).mpr pos,
       (issue30Root_sat Z (φ:=.neg φ) hc ρ 61 link.tree).mpr neg⟩⟩
  obtain ⟨total,forced⟩ := issue30_probe_total C hc ρ input
  refine ⟨Hn,Yn,Fn,positive,negative,⟨real,link.tree.letters.product,
    link.tree.sequences,pos.1,neg.1,?_⟩,forced⟩
  intro x fx
  have pt : Tp_projection_d I ω.val ω.val Yn Fn positive x → M.mem x target :=
    issue30_signed_sound C hc (sign:=true) source trans ω P V σ a₀ hw cert O sh gn
      joint link pos params σC aC tagT operation name correct
  have nt : Tp_projection_d I ω.val ω.val Yn Fn negative x → ¬ M.mem x target :=
    issue30_signed_sound C hc (sign:=false) source trans ω P V σ a₀ hw cert O sh gn
      joint link neg params σC aC tagT operation name correct
  have covered : Tp_projection_d I ω.val ω.val Yn Fn positive x ∨
      Tp_projection_d I ω.val ω.val Yn Fn negative x := total x fx
  exact ⟨⟨pt,fun ax => covered.resolve_right (fun n => nt n ax)⟩,
    ⟨nt,fun ax => covered.resolve_left (fun t => ax (pt t))⟩⟩

#print axioms issue30_tree_from_correct_hulls
end UltimateL.Intro.WeakCollapse
