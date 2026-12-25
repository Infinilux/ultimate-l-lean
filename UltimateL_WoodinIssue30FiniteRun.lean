import UltimateL_WoodinIssue30Address

/-!
# Issue 30: absoluteness of the finite-word query language

The two bounded universes used by the real-template compiler here
are ω and ω^{<ω}, NOT the set of reals. A template receives e, input,
finite oracle prefix and output. Its unbounded word searches are
over the same internally finite words on both sides. This proves
absoluteness; universality or effectivity is a separate question.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

open Relative

private def runInputs : Fin 4 → Term 6 :=
  fun i => [.bound 3,.bound 4,.bound 5,.bound 2].get i

noncomputable def issue30FiniteSchema (ψ : Rt_form_m 4) : UnarySchema 3 :=
  ⟨Definitional.ClosedFormula.of_open
    (.existsE (.existsE (.conj (Formula.isOmega (.bound 1))
      (.conj (fseq_space_m (𝒞:=kpair_convention_l) (.bound 1) (.bound 1) .newest)
        (rt_lower_m ψ (.bound 1) .newest runInputs)))))
    ⟨Formula.isOmega_freeClosed _ rfl,fseq_space_m_freeClosed _ _ _ rfl rfl rfl,
      rt_lower_closed_l _ _ _ _ rfl rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))⟩⟩

theorem issue30_finite_read {w L : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (ψ : Rt_form_m 4) (e a s b : M.Domain) :
    Issue30Label (issue30FiniteSchema ψ) e a s b ↔
      Rt_truth_d w L ψ (fun i => [e,a,s,b].get i) := by
  let ρ : Env M 3 := ⟨fun i => [e,a,s].get i,fun _ => e⟩
  have eq (v S : M.Domain) :
      (fun i => (runInputs i).eval (((ρ.push b).push v).push S)) =
        fun i => [e,a,s,b].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))
  simp only [Issue30Label,issue30FiniteSchema,schema_eval,Formula.satisfies_exists_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_isOmega_iff,fseq_space_sat_l I Z.1,
    rt_lower_sat_l Z.1]
  change (∃ v S, M.IsOmega v ∧ Fseq_space_d I v v S ∧
      Rt_truth_d v S ψ (fun i => (runInputs i).eval (((ρ.push b).push v).push S))) ↔ _
  constructor
  · rintro ⟨v,S,hv,fs,run⟩
    obtain rfl := hw.eq_l Z.1 hv
    obtain rfl := Z.1.eq_of_same_members L S (fun t => (space t).trans (fs t).symm)
    exact eq w L ▸ run
  · intro run
    exact ⟨w,L,hw,space,(eq w L).symm ▸ run⟩

theorem issue30_run_absolute {N : Structure.{0}} (ZN : N.Models ZF) (j : FullMap M N)
    {w L : M.Domain} (hw : M.IsOmega w) (space : Fseq_space_d I w w L)
    (ψ : Rt_form_m 4) (e a s b : M.Domain) :
    Issue30Label (issue30FiniteSchema ψ) e a s b ↔
      Issue30Label (issue30FiniteSchema ψ) (j.map e) (j.map a) (j.map s) (j.map b) := by
  have jw := image_omega_kp_l j.map j.inj j.full Z (ZF.modelsKP ZN) hw
  have js := image_fseq_l Z ZN j.map j.inj j.full hw jw space
  rw [issue30_finite_read Z hw space,issue30_finite_read ZN jw js]
  apply (rt_truth_of_full_real_set j (A:=w) (R:=L) ψ (fun i => [e,a,s,b].get i)).trans
  have eq : j.map ∘ (fun i : Fin 4 => [e,a,s,b].get i) =
      fun i => [j.map e,j.map a,j.map s,j.map b].get i :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))
  rw [eq]
  exact Iff.rfl



/- A single old program works at the true generic. We do not assume
that the old tree computes the same output on all new branches. -/
set_option maxHeartbeats 1800000 in
theorem issue30_uniform_output {w L P V p e y : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (ψ : Rt_form_m 4)
    (ord : Issue30Order (issue30PointedSchema (issue30FiniteSchema ψ)) P V)
    {G : M.Domain → Prop} (gen : Generic_d M P V P G) (gp : G p)
    (program : Issue30Uniform Z (issue30FiniteSchema ψ) w L p e y) :
    let E := extension_l M Z P V P G
    let ZE := preserves_zf_l ord.1 Z gen
    ∀ k : M.Domain → E.Domain, (∀ d, Gval_d M P V P G d (k d)) →
    ∀ H, (∀ t, E.mem t H ↔ ∃ q, G q ∧ k q = t) →
    ∀ h, Issue30Path ZE (k w) (k L) H h →
      Issue30Output ZE (issue30FiniteSchema ψ) (k w) (k L) h (k e) (k y) := by
  intro E ZE k kg H filter h path
  obtain ⟨j,jc,kf,ki⟩ := check_map_l ord.1 Z gen gp
  have eq : j = k := funext fun d => (gval_check_map_l ord.1 Z gen gp j jc _ _).mp (kg d)
  subst j
  let u : FullMap M E := ⟨k,ki,kf⟩
  have kw := image_omega_kp_l k ki kf Z (ZF.modelsKP ZE) hw
  have ks := image_fseq_l Z ZE k ki kf hw kw space
  have sub {a b : M.Domain} (ab : M.MemberSubset a b) : E.MemberSubset (k a) (k b) := by
    intro t ta
    obtain ⟨v,va,rfl⟩ := (kf a t).mp ta
    exact (image_member_l k ki kf).mpr (ab v va)
  obtain ⟨read,_⟩ := issue30_order_reads Z hw space ord
  have good q (gq : G q) := (read q).mp (gen.proper q gq).1
  obtain ⟨v,vp⟩ := (good p gp).1.2.1
  obtain ⟨x,_,fx,_,bx,_⟩ := (good p gp).1.2.2 v vp
  have fy := (program.2 x fx bx).2.1
  refine ⟨(image_member_l k ki kf).mpr program.1,image_function_l k ki kf fy,?_⟩
  intro i iw b bw
  obtain ⟨n,nw,rfl⟩ := (kf w i).mp iw
  obtain ⟨m,mw,rfl⟩ := (kf w b).mp bw
  have digit := issue30_forces_digit Z _ hw space ord gen gp program nw mw
  apply (image_entry_iff_l k ki kf (KP.exists_pair (ZF.modelsKP Z)) ZE.1 n m y).symm.trans
  constructor
  · intro val
    obtain ⟨q,s,gq,st,hit⟩ := digit.1 val
    have sl := (image_member_l k ki kf).mpr ((good q gq).1.1.1 s st.1)
    have stem : ∀ t, E.mem t (k q) → Issue30Comp (M:=E) (k s) t := by
      intro t tq
      obtain ⟨a,aq,rfl⟩ := (kf q t).mp tq
      exact Or.imp sub sub (st.2 a aq)
    have sh := issue30_branch_stem ZE kw ks sl stem path.1
      (path.2 (k q) ((filter _).mpr ⟨q,gq,rfl⟩))
    exact ⟨k s,sl,sh,(issue30_run_absolute Z ZE u hw space ψ e n s m).mp hit⟩
  · rintro ⟨s,sl,sh,hit⟩
    have sp := path.2 (k p) ((filter _).mpr ⟨p,gp,rfl⟩) s sl sh
    obtain ⟨t,tp,rfl⟩ := (kf p s).mp sp
    exact digit.2 t tp ((issue30_run_absolute Z ZE u hw space ψ e n t m).mpr hit)


/-- All old reals have an address if each of them is read by some
uniform ground program on a dense set of ground subtrees. One may
choose a different subtree and program for each old real. -/
theorem issue30_old_addresses {w L R P V : M.Domain} (hw : M.IsOmega w)
    (space : Fseq_space_d I w w L) (ψ : Rt_form_m 4)
    (ord : Issue30Order (issue30PointedSchema (issue30FiniteSchema ψ)) P V)
    {G : M.Domain → Prop} (gen : Generic_d M P V P G)
    (dense : ∀ y, M.mem y R → ∀ p, M.mem p P → ∃ q e, M.mem q P ∧ M.MemberSubset q p ∧
      Issue30Uniform Z (issue30FiniteSchema ψ) w L q e y) :
    let E := extension_l M Z P V P G
    ∀ k : M.Domain → E.Domain, (∀ d, Gval_d M P V P G d (k d)) →
    ∀ H, (∀ t, E.mem t H ↔ ∃ q, G q ∧ k q = t) →
    ∀ x, E.mem x (k R) → ∃ a, E.mem a (k w) ∧
      Issue30Addr (issue30AddressSchema (issue30FiniteSchema ψ)) H a x := by
  intro E k kg H filter x xr
  have ZE := preserves_zf_l ord.1 Z gen
  obtain ⟨q,gq⟩ := gen.inhabited
  obtain ⟨j,jc,kf,ki⟩ := check_map_l ord.1 Z gen gq
  have eq : j = k := funext fun d => (gval_check_map_l ord.1 Z gen gq j jc _ _).mp (kg d)
  subst j
  have kw := image_omega_kp_l k ki kf Z (ZF.modelsKP ZE) hw
  have ks := image_fseq_l Z ZE k ki kf hw kw space
  obtain ⟨y,yr,rfl⟩ := (kf R x).mp xr
  obtain ⟨p,e,gp,program⟩ := issue30_meets_uniform Z _ hw space ord gen (dense y yr)
  obtain ⟨h,path,only⟩ := issue30_generic_path Z hw space ord gen k kg H filter
  have out := issue30_uniform_output Z hw space ψ ord gen gp program k kg H filter h path
  exact ⟨k e,out.1,(issue30_address_denote ZE _ kw ks path only _ _).mpr out⟩

#print axioms issue30_finite_read
#print axioms issue30_run_absolute
#print axioms issue30_uniform_output
#print axioms issue30_old_addresses
end UltimateL.Intro.WeakCollapse
