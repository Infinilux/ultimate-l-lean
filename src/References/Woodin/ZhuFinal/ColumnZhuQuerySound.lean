import ColumnZhuQueryCover
import YesMetaZFC.SetTheory.Stationary.CountableSharpInitialTrees
namespace YesMetaZFC.SetTheory.Stationary
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 5000000

/-- Genuine local good-hull agreement for one fixed formula. Quantifies only actual
collapsed hulls, their actual generic filters and evaluations, not trees. The
stationary tower argument supplies precisely this kind of correctness. -/
noncomputable def VpQueryGoodHull (φ : Formula 1 4)
    {c X R : M.Domain} (src : Smem_d I c X R)
    (ω P Q σ a₀ : (smdl_structure_l I (R := R) src.1.2.1).Domain)
    (_cert : Zc_model_d I ω.val c X R) (hw : M.IsOmega ω.val)
    (χ V f : M.Domain) (A : M.Domain → Prop) : Prop :=
  ∀ N cN H B π j cB RB P' Q' G,
    ∀ collapse : Gh_collapse_d Z ω.val c X N cN P.val Q.val H B π j cB RB P' Q' G,
    Fs_closed_d I ω.val f N →
    ∀ {κ V'}, Rd_entry_d χ κ π → Rd_entry_d V V' π →
    ∀ x (s : Bool) (hwB : M.mem ω.val B),
      let U := smdl_structure_l I (R := RB) collapse.model.1.2.1
      let hU := ZFC.models_zf_l (collapse.theory.native_l I Z hw)
      let p : U.Domain := ⟨P',(collapse.collapse.function.bound_l collapse.conditions).2⟩
      let t : U.Domain := ⟨Q',(collapse.collapse.function.bound_l collapse.order).2⟩
      ∀ σ' a' τ' b' p' : U.Domain,
      Rd_entry_d σ.val σ'.val π → Rd_entry_d a₀.val a'.val π →
      M.mem b'.val G → M.mem p'.val G →
      Fn0_d ω.val ω.val x →
      Qs_force_d (vpQuerySign φ s) p t σ' ⟨ω.val,hwB⟩ a' τ' b' p' →
      Fn_value_d hU Subtype.val p t p ⟨ω.val,hwB⟩ τ' (fun p=>M.mem p.val G) x →
      if s then A x else ¬ A x

theorem vp_query_tree_sound {φ : Formula 1 4} (hc : φ.FreeClosed) {s : Bool}
    {c X R u S L T E K Wₛ U J Ys ds hs Fs As Zg Yg dg hg lg rg Fg Ag C Z₀ W Y a b c' d' l r F A₀
      de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An Aq x χ V f t₀ : M.Domain}
    (src : Smem_d I c X R) (tr : M.TransitiveSet X)
    (ω P Q σ a₀ : (smdl_structure_l I (R := R) src.1.2.1).Domain) (cert : Zc_model_d I ω.val c X R)
    (hw : M.IsOmega ω.val)
    (O : Cond_order_d (smdl_structure_l I (R := R) src.1.2.1) P Q P)
    (sh : Sh_tree_d Z ω.val c X R u S L T E K Wₛ U J Ys ds hs Fs As)
    (gn : Gn_tree_d Z ω.val X P.val Q.val Zg Yg dg hg lg rg Fg Ag)
    (joint : Jt_tree_d Z ω.val X P.val C Ys Yg Zg Fs As Fg Ag ds dg hg lg Z₀ W Y a b c' d' l r F A₀)
    (link : Nr_link_d Z joint Q.val de df Zn Wn Hn an bn cn dn ln rn Yn dx dh Fn An)
    (tree : Qs_tree_d Z (vpQuerySign φ s) link.tree σ.val a₀.val Aq)
    (params : Jt_params_d ω.val X P.val Q.val C)
    (χC : ∃ i, Rd_entry_d i χ C) (vC : ∃ i, Rd_entry_d i V C)
    (σC : ∃ i, Rd_entry_d i σ.val C) (aC : ∃ i, Rd_entry_d i a₀.val C)
    (label : M.mem t₀ T)
    (op : ∀ v p y, (kp_pair_l (ZF.modelsKP Z)).Codes p t₀ v → (Rd_entry_d p y K ↔ Rd_entry_d v y f))
    (A : M.Domain → Prop)
    (good : VpQueryGoodHull CM φ src ω P Q σ a₀ cert hw χ V f A)
    (projected : Tp_projection_d I ω.val ω.val Yn Fn Aq x) :
    if s then A x else ¬ A x := by
  obtain_dep ⟨q,fq,branch,proj⟩ := projected
  obtain_dep ⟨x',h,t,z,q₀,u₀,v,w,N,cN,RN,H,B,π,j,cB,RB,P',Q',G,fx,cols,_,_,hull,count,closed,collapse,
    constants,hwB,σ',a',τ',b',p',σπ,aπ,hb,hp,force,named⟩ :=
    tree.sound_l Z (vpQuerySign_closed φ hc s) src tr ω P Q σ a₀ hw cert O sh gn joint link params σC aC fq branch
  have col : Fseq_recode_d I dx q x := by
    refine ⟨proj.1.1.1,fun i y => ?_⟩
    constructor
    · intro edge
      obtain_dep ⟨v,p,iv,pair⟩ := (proj.2 i y).mp edge
      exact ⟨v,iv,(link.tree.letters.read v y p (fq.output_mem_of_pairMember iv) pair).1⟩
    · rintro ⟨v,iv,vy⟩
      have vY := fq.output_mem_of_pairMember iv
      obtain_dep ⟨a,_,p,_,pair⟩ := (link.tree.letters.product v).mp vY
      have eq := link.tree.letters.query.1.2 v y a vy (link.tree.letters.read v a p vY pair).1
      subst a
      exact (proj.2 i y).mpr ⟨v,p,iv,pair⟩
  have eq := cols.query.unique_l I Z.1 col
  subst x'
  have contains {a : M.Domain} (h : ∃ i, Rd_entry_d i a C) : ∃ a', Rd_entry_d a a' π ∧ Rd_entry_d a' a j := by
    obtain_dep ⟨i,ia⟩ := h
    exact constants i a ia
  obtain_dep ⟨κ,χπ,κj⟩ := contains χC
  obtain_dep ⟨V',vπ,vj⟩ := contains vC
  obtain_dep ⟨_,_,wπ,_⟩ := collapse.numbers_l Z hw src tr
  have fs : Fs_closed_d I ω.val f N := fun n v y hn fv vy => by
    obtain_dep ⟨p,pair⟩ := (kp_pair_l (ZF.modelsKP Z)).total t₀ v
    exact closed y ⟨n,v,t₀,p,hn,fv,label,pair,(op v p y pair).mpr vy⟩
  exact good N cN H B π j cB RB P' Q' G collapse fs χπ vπ x s hwB σ' a' τ' b' p' σπ aπ hb hp fx force named

#print axioms vp_query_tree_sound
end YesMetaZFC.SetTheory.Stationary

