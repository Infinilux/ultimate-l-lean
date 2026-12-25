import YesMetaZFC.Model.SetTheory.EM.BlueprintImage

/-! Steel DMT 6.4, Case 2: the entire exact n-type of a measured
marked diagram descends to the original model, even when the
indiscernible sequence and the entire diagram do not.  The n here is
internal, not an externally standard natural number. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal
open YesMetaZFC.Model.Forcing.Internal

variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF)
variable (e : N.Domain → M.Domain) (ei : Function.Injective e)
  (ef : ∀ a y, M.mem y (e a) ↔ ∃ x, N.mem x a ∧ e x = y)
local_alias "kN" => ZF.modelsKP W
local_alias "kM" => ZF.modelsKP Z
local_alias "I" => kp_pair_l kN
local_alias "K" => kp_pair_l kM

include ei ef

/-- The pool of source formula/arity/finite parameter triples is literally
the same after transport. The powersets and color tables need not agree. -/
theorem marked_formula_pool_image {w κ c X B u C Q S P T J A F : N.Domain}
    {C' Q' S' P' T' J' A' F' : M.Domain}
    (hw : N.IsOmega w) (hw' : M.IsOmega (e w))
    (f : Mc_family_d kN w κ c X B u C Q S P T J A F)
    (g : Mc_family_d kM (e w) (e κ) (e c) (e X) (e B) (e u) C' Q' S' P' T' J' A' F') :
    e J = J' := by
  have codes := YesMetaZFC.SetTheory.Internal.image_scode_l e ei ef W Z hw hw' f.codes
  have ce : e C = C' := Z.1.eq_of_same_members _ _ fun j =>
    (codes j).trans (g.codes j).symm
  have params := YesMetaZFC.Model.Forcing.Internal.image_fseq_l W Z e ei ef hw hw' f.params
  have qe : e Q = Q' := Z.1.eq_of_same_members _ _ fun j =>
    (params j).trans (g.params j).symm
  have labels := image_product_l (hEN := Z.1) (hPN := KP.exists_pair kM) e ei ef f.labels
  rw [ce] at labels
  have te : e T = T' := Z.1.eq_of_same_members _ _ fun j =>
    (labels j).trans (g.labels j).symm
  have dom := image_product_l (hEN := Z.1) (hPN := KP.exists_pair kM) e ei ef f.domain
  rw [te,qe] at dom
  exact Z.1.eq_of_same_members _ _ fun j => (dom j).trans (g.domain j).symm

/-- Every literal outer arity slice of the marked blueprint is the image
of one set in N. No elementarity of N in M and no prior diagram in N are
assumed; a finite increasing tuple is pulled back and evaluated on the
actual common set structure. -/
theorem measured_type_slice_native {w κ c X R B u : N.Domain}
    {C' Q' S' P' T' J' A' F' H Δ δ g n : M.Domain}
    (hw : N.IsOmega w) (hw' : M.IsOmega (e w))
    (src : Smdl_d I c X R) (bx : N.MemberSubset B X) (ux : N.mem u X)
    (kx : N.MemberSubset κ X)
    (f' : Mc_family_d kM (e w) (e κ) (e c) (e X) (e B) (e u) C' Q' S' P' T' J' A' F')
    (bp : Bp_set_d K (e w) (e c) (e X) (e B) (e u) H J' Δ)
    (ind : Mc_indiscernible_d K (e w) (e c) (e X) (e B) (e u) H)
    (hk : M.MemberSubset H (e κ))
    (en : M.IsSetFunctionFromTo K g δ H) (inc : M.IsIncreasingOrdinalSequence K g δ)
    (long : M.MemberSubset (e w) δ) (hn : M.mem n (e w)) :
    ∃ V : N.Domain, ∀ j, M.mem j (e V) ↔ M.mem j Δ ∧ Mc_arity_d K j n := by
  have em {a b} : M.mem (e a) (e b) ↔ N.mem a b := image_member_l e ei ef
  obtain_dep ⟨C,Q,S,P,T,J,A,F,f⟩ := mc_family_exists_l W hw κ c X B u
  have jj := marked_formula_pool_image W Z e ei ef hw hw' f f'
  obtain_dep ⟨L,s,_,sub,_,sf,si⟩ := bp_initial_exists_l K Z (hw'.members_areOrdinals kM n hn)
    (fun i hi => long i (hw'.transitive kM n hn i hi)) en inc
  have sh := sf.1.1.mono_target_l K sub
  obtain_dep ⟨n₀,s₀,nw,fs,rfl,rfl⟩ := image_finite_function_pull_l W Z e ei ef hw hw' hn (sh.mono_target_l K hk)
  obtainₛ V, sep := ⟪j ∈ J | Mc_at_d(w,κ,c,X,B,u,j,s₀)⟫ using I
  have same (j : N.Domain) (hj : N.mem j J) :
      N.mem j V ↔ M.mem (e j) Δ ∧ Mc_arity_d K (e j) (e n₀) := by
    obtain_dep ⟨v,hv,p,hp,jp⟩ := (f.domain j).mp hj
    obtain_dep ⟨a,ha,n,na,va⟩ := (f.labels v).mp hv
    obtain_dep ⟨l,F₀,r,ac⟩ := (f.codes a).mp ha
    obtain_dep ⟨m,mw,pf⟩ := (f.params p).mp hp
    have task : Mc_task_d I j a n p := ⟨v,va,jp⟩
    have tk : Mc_task_d K (e j) (e a) (e n) (e p) :=
      ⟨e v,image_kpair_l e ef va,image_kpair_l e ef jp⟩
    have read (eqn : n = n₀) : M.mem (e j) Δ ↔ Mc_truth_d I w c X B u n a p s₀ := by
      subst n
      have ac' : Sformula_d K (e w) (e a) (e l) (e F₀) (e r) :=
        ⟨image_kpair_l e ef ac.1,(YesMetaZFC.SetTheory.Internal.image_sfm_l e ei ef W Z hw hw').mp ac.2.1,em.mpr ac.2.2⟩
      exact (bp.read_l K ind (jj ▸ em.mpr hj) tk ac' hn (em.mpr mw)
        (fn0_of_function_l kM (image_function_l (hEN := Z.1) (hPN := KP.exists_pair kM) e ei ef pf))
        (fn0_of_function_l kM sh) si).trans
        (image_mc_truth_l W Z e ei ef hw hw' src bx ux nw mw pf (fs.mono_target_l I kx) ac).symm
    constructor
    · intro jv
      obtain_dep ⟨a',n',p',tk',st,tr⟩ := ((sep j).mp jv).2
      obtain ⟨rfl,rfl,rfl⟩ := task.unique_l I tk'
      have eqn := st.2.1.eq W.1 fs.2.1
      exact ⟨(read eqn).mpr tr,eqn ▸ ⟨e a,e p,tk⟩⟩
    · rintro ⟨jd,b,q,tq⟩
      have eqn := ei (tk.unique_l K tq).2.1
      exact (sep j).mpr ⟨hj,a,n,p,task,eqn.symm ▸ fs,(read eqn).mp jd⟩
  refine ⟨V, fun j => ⟨?_,?_⟩⟩
  · intro jv
    obtain ⟨i,iv,rfl⟩ := (ef V j).mp jv
    exact (same i ((sep i).mp iv).1).mp iv
  · intro mem
    obtain ⟨i,ij,rfl⟩ := (ef J j).mp (jj.symm ▸ ((bp j).mp mem.1).1)
    exact em.mpr ((same i ij).mpr mem)

/-- Descent survives any fixed *native* real coding relation, including
non-functional codes. The row criterion on the right uses the actual
outer blueprint and its literal arity, not a fresh internal diagram. -/
theorem measured_real_query_slice {w κ c X R B u ℝ G : N.Domain}
    {C' Q' S' P' T' J' A' F' H Δ δ g n : M.Domain}
    (hw : N.IsOmega w) (hw' : M.IsOmega (e w))
    (src : Smdl_d I c X R) (bx : N.MemberSubset B X) (ux : N.mem u X)
    (kx : N.MemberSubset κ X)
    (f' : Mc_family_d kM (e w) (e κ) (e c) (e X) (e B) (e u) C' Q' S' P' T' J' A' F')
    (bp : Bp_set_d K (e w) (e c) (e X) (e B) (e u) H J' Δ)
    (ind : Mc_indiscernible_d K (e w) (e c) (e X) (e B) (e u) H)
    (hk : M.MemberSubset H (e κ))
    (en : M.IsSetFunctionFromTo K g δ H) (inc : M.IsIncreasingOrdinalSequence K g δ)
    (long : M.MemberSubset (e w) δ) (hn : M.mem n (e w)) :
    ∃ A : N.Domain, N.MemberSubset A ℝ ∧ ∀ b, M.mem b (e A) ↔
      M.mem b (e ℝ) ∧ ∃ j, Rd_entry_d (M:=M) b j (e G) ∧ M.mem j Δ ∧ Mc_arity_d K j n := by
  obtain ⟨V, hv⟩ := measured_type_slice_native W Z e ei ef hw hw' src bx ux kx f' bp ind hk en inc long hn
  obtainₛ A, sep := ⟪b ∈ ℝ | ∃ j ∈ V, rd_entry0_sat_l(b,j,G)⟫ using I
  have ent := image_entry_iff_l e ei ef (KP.exists_pair kN) Z.1
  refine ⟨A, fun b h => ((sep b).mp h).1,fun b => ⟨?_,?_⟩⟩
  · intro ha
    obtain ⟨x,hx,rfl⟩ := (ef A b).mp ha
    obtain ⟨xr,j,jv,reader⟩ := (sep x).mp hx
    exact ⟨(ef ℝ _).mpr ⟨x,xr,rfl⟩,e j,(ent x j G).mp reader,
      (hv (e j)).mp ((ef V _).mpr ⟨j,jv,rfl⟩)⟩
  · rintro ⟨br,j,reader,yes⟩
    obtain ⟨x,xr,rfl⟩ := (ef ℝ b).mp br
    obtain ⟨i,iv,rfl⟩ := (ef V j).mp ((hv j).mpr yes)
    exact (ef A _).mpr ⟨x,(sep x).mpr ⟨xr,i,iv,(ent x i G).mpr reader⟩,rfl⟩

#print axioms measured_type_slice_native
#print axioms measured_real_query_slice
end UltimateL.Intro.RankMarker.SteelCaseTwo
