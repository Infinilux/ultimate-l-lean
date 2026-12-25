import UltimateL_WoodinIssue30ProbeCertificate

/-!
# Issue 30: soundness from a club of generically correct hulls

Correctness is a truth statement about the generic extension of a
collapsed hull and the original set A.  It mentions neither a tree,
a branch, nor a condition forcing the answer.  The graph witnessing
closure of a club is specified independently of the Skolem tree.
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

/-- The parameters of the formula are the value of the selected
forcing name, checked ω, the checked set parameter and the queried
real. Both σ and the set parameter are pulled back by the same π.
The dummy name may in particular be empty. -/
def Issue30Correct (w c X R P V σ a f A : M.Domain)
    (φ : Formula 1 4) (hw : M.IsOmega w) : Prop :=
  ∀ N cN RN H B π j cB RB P' V' G,
    Gh_model_d Z w c X R N cN RN P V H →
    M.CardinalLessOrEqual I N w → Fs_closed_d I w f N →
    ∀ h : Gh_collapse_d Z w c X N cN P V H B π j cB RB P' V' G,
      let D := smdl_structure_l I (R:=RB) h.model.1.2.1
      let W := ZFC.models_zf_l (h.theory.native_l I Z hw)
      let p : D.Domain := ⟨P',(h.collapse.function.bound_l h.conditions).2⟩
      let t : D.Domain := ⟨V',(h.collapse.function.bound_l h.order).2⟩
      let g := fun z : D.Domain => M.mem z.val G
      let E := extension_l D W p t p g
      ∀ hwB : M.mem w B, ∀ σ' a' : D.Domain,
        Rd_entry_d σ σ'.val π → Rd_entry_d a a'.val π →
        ∀ (x : M.Domain) (k : D.Domain → E.Domain) (v y : E.Domain),
          Fn0_d w w x → (∀ z, Gval_d D p t p g z (k z)) →
          Qval_d D p t p g σ' v → Fn0_d (k ⟨w,hwB⟩) (k ⟨w,hwB⟩) y →
          Fn_read_d (M:=M) Subtype.val k y x →
          (Formula.satisfies (⟨fun i => [v,k ⟨w,hwB⟩,k a',y].get i,fun _ => v⟩ :
            Env E 4) φ ↔ M.mem x A)

set_option maxHeartbeats 1800000 in
/-- Apply correctness to the actual collapsed hull of the branch.
In particular its true generic and the name of the queried real
are obtained, not passed in by the caller. -/
theorem issue30_signed_sound {φ : Formula 1 4} (hc : φ.FreeClosed) {sign : Bool}
    {c X R u S L T E K Ws D J Ys ds hs Fs As Zg Yg dg hg lg rg Fg Ag C₀ Z₀ W Y a b c' d' l r F A de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An Bq x f tag target}
    (source : Smem_d I c X R) (trans : M.TransitiveSet X)
    (ω P V σ a₀ : (smdl_structure_l I (R := R) source.1.2.1).Domain)
    (hw : M.IsOmega ω.val) (cert : Zc_model_d I ω.val c X R)
    (O : Cond_order_d (smdl_structure_l I (R := R) source.1.2.1) P V P)
    (sh : Sh_tree_d Z ω.val c X R u S L T E K Ws D J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω.val X P.val V.val Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω.val X P.val C₀ Ys Yg Zg Fs As Fg Ag ds dg hg lg Z₀ W Y a b c' d' l r F A)
    (link : Nr_link_d Z joint V.val de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (tree : Qs_tree_d Z (if sign then φ else .neg φ) link.tree σ.val a₀.val Bq)
    (params : Jt_params_d ω.val X P.val V.val C₀)
    (σC : ∃ i, Rd_entry_d i σ.val C₀) (aC : ∃ i, Rd_entry_d i a₀.val C₀)
    (tagT : M.mem tag T)
    (operation : ∀ v p y, I.Codes p tag v → (Rd_entry_d p y K ↔ Rd_entry_d v y f))
    (name : Name_d (smdl_structure_l I (R:=R) source.1.2.1) P σ)
    (correct : Issue30Correct C ω.val c X R P.val V.val σ.val a₀.val f target φ hw)
    (projected : Tp_projection_d I ω.val ω.val Yn Fn Bq x) :
    if sign then M.mem x target else ¬ M.mem x target := by
  have closed : (if sign then φ else (Definitional.Formula.neg φ)).FreeClosed := by
    cases sign <;> exact hc
  obtain ⟨v,fv,branch,proj⟩ := projected
  obtain ⟨x',h',t',z',v',u',m',n',N,cN,RN,H,B,π,j,cB,RB,P',V',G,
    fx,cols,_,_,hull,count,closedN,collapse,_,hwB,σ',a',τ',b',p',σπ,aπ,hb,hp,force,named⟩ :=
    tree.sound_l Z closed source trans ω P V σ a₀ hw cert O sh gn joint link params σC aC fv branch
  have col : Fseq_recode_d I dx v x := by
    refine ⟨proj.1.1.1,fun i y => ?_⟩
    constructor
    · intro e
      obtain ⟨z,t,iz,pair⟩ := (proj.2 i y).mp e
      exact ⟨z,iz,(link.tree.letters.read z y t (fv.output_mem_of_pairMember iz) pair).1⟩
    · rintro ⟨z,iz,zy⟩
      have hz := fv.output_mem_of_pairMember iz
      obtain ⟨a,_,t,_,pair⟩ := (link.tree.letters.product z).mp hz
      have eq := link.tree.letters.query.1.2 z y a zy (link.tree.letters.read z a t hz pair).1
      subst a
      exact (proj.2 i y).mpr ⟨z,t,iz,pair⟩
  have eq := cols.query.unique_l I Z.1 col
  subst x'
  have closedF : Fs_closed_d I ω.val f N := by
    intro n v y hn fv vy
    obtain ⟨p,pair⟩ := I.total tag v
    exact closedN y ⟨n,v,tag,p,hn,fv,tagT,pair,(operation v p y pair).mpr vy⟩
  let U := smdl_structure_l I (R:=RB) collapse.model.1.2.1
  let W := ZFC.models_zf_l (collapse.theory.native_l I Z hw)
  let L := smdl_structure_l I (R:=R) source.1.2.1
  let WL := ZFC.models_zf_l (cert.native_l I Z hw)
  let p : U.Domain := ⟨P',(collapse.collapse.function.bound_l collapse.conditions).2⟩
  let t : U.Domain := ⟨V',(collapse.collapse.function.bound_l collapse.order).2⟩
  let w : U.Domain := ⟨ω.val,hwB⟩
  let G₀ := fun z : U.Domain => M.mem z.val G
  obtain ⟨e,elem,values⟩ := collapse.embedding.project_l I Z hw collapse.model.1 source.1
  have back (z : U.Domain) (a : M.Domain) (az : Rd_entry_d a z.val π) : (e z).val = a :=
    collapse.embedding.1.1.1.2 _ _ _ (values z) ((collapse.inverse_entries a z.val).mpr az)
  have ep : e p = P := Subtype.ext (back p P.val collapse.conditions)
  have et : e t = V := Subtype.ext (back t V.val collapse.order)
  have es : e σ' = σ := Subtype.ext (back σ' σ.val σπ)
  have ord : Cond_order_d U p t p := by
    let η : Env U 3 := ⟨fun i => [p,t,p].get i,fun _ => p⟩
    apply (cond_order_sat_l W.1 η (.bound 0) (.bound 1) (.bound 2)).mp
    apply (elem (cond_order_m (.bound 0) (.bound 1) (.bound 2)) (by simp -implicitDefEqProofs) η).mpr
    apply (cond_order_sat_l WL.1 (image_env_l e η) (.bound 0) (.bound 1) (.bound 2)).mpr
    change Cond_order_d L (e p) (e t) (e p)
    simpa only [ep,et] using O
  have gen := ((collapse.model.generic_code_l I Z.1 collapse.transitive
    (ZF.modelsKP W) p t p G).mp collapse.generic).2
  have nσ : Name_d U p σ' := (em_name_l W.1 WL.1 e elem).mpr (by rwa [ep,es])
  obtain ⟨k,y,yq,ground,typed,read⟩ := named
  obtain ⟨z,zq⟩ := name_value_l (R:=t) (z:=p) (U:=G₀) nσ
  have eq := correct N cN RN H B π j cB RB P' V' G hull count closedF collapse
    hwB σ' a' σπ aπ x k z y fx ground zq typed read
  have sat := (qs_truth_l W ord gen closed (ω:=w) (a:=a') (b:=b') hb k ground zq yq).mp
    ⟨p',hp,force⟩
  cases sign
  · exact (not_congr eq).mp ((Formula.satisfies_neg_iff _ _).mp sat)
  · exact eq.mp sat

#print axioms issue30_signed_sound
end UltimateL.Intro.WeakCollapse
