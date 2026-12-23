import UltimateL_WoodinGHMartinLexAlphabet
import UltimateL_WoodinGHMartinStarComplement
import YesMetaZFC.SetTheory.Descriptive.Tree.HistoryTree

/-! The ordinary tree for the complement of the Martin strategy set is
constructed on a fixed lexicographic chart. A prescribed raw branch is
preserved in both directions, not merely the nonemptiness of its fiber. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l (ZF.modelsKP Z)

/-- Fix the left sequence AND the right sequence, rather than just the
existence of some branch having the given left projection. -/
theorem gh_martin_play_zip_iff {w Y Q F T x y b : M.Domain} (hw : M.IsOmega w)
    (pair : M.IsCartesianProduct J Q w Y) (space : Fseq_space_d J w Q F)
    (xf : Fn0_d w w x) (yf : Fn0_d w Y y) (bf : Fn0_d w Q b) (zip : Td_zip_d x y b) : GhPlayBranch (M:=M) w Y Q T x y ↔ Branch_d F T b := by
  constructor
  · intro p
    rw [tree_branch_l J Z hw space (fn0_function_l K bf)]
    intro n nw
    obtain ⟨s,sf,sc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K xf) nw
    obtain ⟨v,vf,vc,_⟩ := ds_prefix_l J Z hw (fn0_function_l K yf) nw
    have sx := (ds_restrict_iff_l J sf (fn0_function_l K xf).1).mp sc
    have vy := (ds_restrict_iff_l J vf (fn0_function_l K yf).1).mp vc
    have sfn := fn0_of_function_l K sf
    have vfn := fn0_of_function_l K vf
    obtain ⟨r,rt,rf,sz⟩ := p.2.2 n nw s v sfn sx vfn vy
    exact ⟨r,rt,(ds_restrict_iff_l J (fn0_function_l K rf) (fn0_function_l K bf).1).mpr
      ((Td_zip_d.subset_l Z sfn vfn rf sz zip).mpr ⟨sx,vy⟩)⟩
  · intro br
    refine ⟨xf,yf,?_⟩
    intro n nw s v sf sx vf vy
    obtain ⟨r,rf,sz⟩ := td_zip_exists_l Z pair sf vf
    have rb := (Td_zip_d.subset_l Z sf vf rf sz zip).mpr ⟨sx,vy⟩
    exact ⟨r,br r ((space r).mpr ⟨n,nw,fn0_function_l K rf⟩) rb,rf,sz⟩

/-- Lift an actual chart relation on right-hand paths through their
pointwise zip with a fixed left strategy. -/
private theorem recode_zip {w D E A Q u j σ r h b c : M.Domain}
    (cj : CoordInj Z w D E A Q u j)
    (bf : Fn0_d w A b) (cf : Fn0_d w Q c)
    (hr : Fseq_recode_d J u r h) (bz : Td_zip_d σ r b) (cz : Td_zip_d σ h c) :
    Fseq_recode_d J j b c := by
  refine ⟨(fn0_function_l K cf).1.1,?_⟩
  intro i q
  constructor
  · intro iq
    obtain ⟨a,y,ia,iy,qay⟩ := (cz i q).mp iq
    obtain ⟨z,iz,zy⟩ := (hr.2 i y).mp iy
    obtain ⟨p,paz⟩ := J.total a z
    have ip := (bz i p).mpr ⟨a,z,ia,iz,paz⟩
    exact ⟨p,ip,(cj.graph p q).mpr ⟨(bf.bound_l ip).2,(cf.bound_l iq).2,a,z,y,paz,qay,zy⟩⟩
  · rintro ⟨p,ip,pq⟩
    obtain ⟨a,z,ia,iz,paz⟩ := (bz i p).mp ip
    obtain ⟨_,_,a',z',y,paz',qay,zy⟩ := (cj.graph p q).mp pq
    obtain ⟨rfl,rfl⟩ := J.injective paz paz'
    exact (cz i q).mpr ⟨a,y,ia,(hr.2 i y).mpr ⟨z,iz,zy⟩,qay⟩

private theorem reverse_path {w Q P D L h r : M.Domain}
    (bij : M.IsSetBijectionFromTo J D P Q) (invert : ∀ i j, Rd_entry_d i j L ↔ Rd_entry_d j i D)
    (hf : Fn0_d w P h) (hr : Fseq_recode_d J D h r) :
    Fseq_recode_d J L r h := by
  refine ⟨(fn0_function_l K hf).1.1,?_⟩
  intro i p
  constructor
  · intro ip
    obtain ⟨q,_,pq⟩ := bij.1.1.2.2 p (hf.bound_l ip).2
    exact ⟨q,(hr.2 i q).mpr ⟨p,ip,pq⟩,(invert q p).mpr pq⟩
  · rintro ⟨q,iq,qp⟩
    obtain ⟨p',ip',pq⟩ := (hr.2 i q).mp iq
    exact bij.1.2 p' p q pq ((invert q p).mp qp) ▸ ip'

/-- `D` reads each packed (input digit, original ordinal) in that order.
`U` is on `w × δ`. Every specified evaluation witness is transported,
and every numerical branch can be unpacked using the same D. -/
theorem gh_martin_lex_dual_chart {w R θ I e P Q T : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I) (num : M.IsSetFunctionFromTo J e I w)
    (th : Theta J R θ) (pt : M.mem P θ) (pair : M.IsCartesianProduct J Q w P) :
    ∃ δ D A F U, M.mem δ θ ∧ GhMSLexChart Z w P Q δ D ∧ M.IsCartesianProduct J A w δ ∧
      Fseq_space_d J w A F ∧ Tree_d F U ∧
      (∀ σ x y f h r, Fn0_d w w σ → Fn0_d w w x → Fn0_d w w y → Fn0_d w P f →
        Fn0_d w Q h → Fn0_d w δ r → Td_zip_d x f h → Fseq_recode_d J D h r →
        GhMSEval (M:=M) w e σ x y → (GhPlayBranch (M:=M) w δ A U σ r ↔ GhPlayBranch (M:=M) w P Q T y f)) ∧
      (∀ r, Fn0_d w δ r → ∃ x f h, Fn0_d w w x ∧ Fn0_d w P f ∧ Fn0_d w Q h ∧
        Td_zip_d x f h ∧ Fseq_recode_d J D h r) := by
  obtain ⟨δ,D,dt,chart⟩ := gh_martin_input_first_alphabet Z real th pt pair
  obtain ⟨L,bi,inv⟩ := ZF.exists_inverseBijectionWithPairs Z J chart.1
  obtainₛ O,prod := ⟪w × Q⟫ using J
  obtainₛ A,prod' := ⟪w × δ⟫ using J
  obtain ⟨H,fs⟩ := ZF.fseq_space_exists_l J Z real.1 O
  obtain ⟨F,fs'⟩ := ZF.fseq_space_exists_l J Z real.1 A
  obtain ⟨S,tree,star⟩ := gh_martin_star_complement_tree Z real.1 idx num (P:=P) (Q:=Q) fs T
  obtain ⟨j,cj⟩ := exists_coord_inj Z prod' prod bi.1
  obtain ⟨U,pull⟩ := tr_pull_exists_l J Z j F S
  have tr := Tr_pull_d.tree_l J Z cj.inj.1 fs' fs tree pull
  refine ⟨δ,D,A,F,U,dt,chart,prod',fs',tr,?_,?_⟩
  · intro σ x y f h r sf xf yf ff hf rf zh dr ev
    obtain ⟨b,bf,bz⟩ := td_zip_exists_l Z prod' sf rf
    obtain ⟨c,cf,cz⟩ := td_zip_exists_l Z prod sf hf
    have rh := reverse_path Z chart.1 inv hf dr
    have bc := recode_zip Z cj bf cf rh bz cz
    have same := Tr_pull_d.branch_l J Z real.1 cj.inj.1 fs' fs pull (fn0_function_l K bf) bc
    exact (gh_martin_play_zip_iff Z real.1 prod' fs' sf rf bf bz).trans
      (same.trans (star σ x y f h c sf xf yf ff hf cf zh cz ev))
  · intro r rf
    obtain ⟨h,hf,rh⟩ := ZF.fseq_compose_l J Z bi.1.1 (fn0_function_l K rf)
    have hfun := fn0_of_function_l K hf
    obtain ⟨x,f,xf,ff,zip⟩ := gh_unpack Z pair hfun
    exact ⟨x,f,h,xf,ff,hfun,zip,reverse_path Z bi (fun p q => (inv q p).symm) rf rh⟩


open UltimateL.Sealing.Reduction

/-- The same lexicographic tree projects to the actual complement of A*
and transports every specified negative evaluation branch. The certificate
does not change the prescribed enumeration or the source tree. -/
theorem gh_martin_lex_dual_actual {w R θ I e P Q G T E N : M.Domain}
    (real : Baire_d J w R) (idx : Fseq_space_d J w w I) (num : M.IsSetFunctionFromTo J e I w)
    (th : Theta J R θ) (pt : M.mem P θ) (pair : M.IsCartesianProduct J Q w P)
    (space : Fseq_space_d J w Q G)
    (pr : ∀ y, Fn0_d w w y → (Tp_projection_d J w w Q G T y ↔ M.mem y N))
    (neg : ∀ y, M.mem y N ↔ M.mem y R ∧ ¬ M.mem y E) :
    ∃ δ D A F U, M.mem δ θ ∧ GhMSLexChart Z w P Q δ D ∧ M.IsCartesianProduct J A w δ ∧
      Fseq_space_d J w A F ∧ Tree_d F U ∧
      (∀ σ, Fn0_d w w σ → (Tp_projection_d J w w A F U σ ↔ ¬ GhMSGood (M:=M) w R e E σ)) ∧
      (∀ σ x y f h r, Fn0_d w w σ → Fn0_d w w x → Fn0_d w w y → Fn0_d w P f →
        Fn0_d w Q h → Fn0_d w δ r → Td_zip_d x f h → Fseq_recode_d J D h r →
        GhMSEval (M:=M) w e σ x y → (GhPlayBranch (M:=M) w δ A U σ r ↔ GhPlayBranch (M:=M) w P Q T y f)) ∧
      (∀ r, Fn0_d w δ r → ∃ x f h, Fn0_d w w x ∧ Fn0_d w P f ∧ Fn0_d w Q h ∧
        Td_zip_d x f h ∧ Fseq_recode_d J D h r) := by
  obtain ⟨δ,D,A,F,U,dt,chart,prod,fs,tree,same,cover⟩ := gh_martin_lex_dual_chart Z (T:=T) real idx num th pt pair
  refine ⟨δ,D,A,F,U,dt,chart,prod,fs,tree,?_,same,cover⟩
  intro σ sf
  constructor
  · intro hit good
    obtain ⟨r,br⟩ := gh_play_branch Z prod fs sf hit
    obtain ⟨x,f,h,xf,ff,hf,zip,dr⟩ := cover r br.2.1
    obtain ⟨y,yf,ev⟩ := gh_martin_eval_exists Z real.1 idx num sf xf
    have raw := (same σ x y f h r sf xf yf ff hf br.2.1 zip dr ev).mp br
    exact ((neg y).mp ((pr y yf).mp (gh_play_projects_real Z real.1 pair space raw))).2
      (good x ((real.2 x).mpr (fn0_function_l K xf)) y ((real.2 y).mpr (fn0_function_l K yf)) ev)
  · intro notGood
    have fail : ∃ x, M.mem x R ∧ ∃ y, M.mem y R ∧ GhMSEval (M:=M) w e σ x y ∧ ¬ M.mem y E :=
      Classical.byContradiction fun none => notGood (fun x xr y yr ev =>
        Classical.byContradiction fun no => none ⟨x,xr,y,yr,ev,no⟩)
    obtain ⟨x,xr,y,yr,ev,no⟩ := fail
    have xf := fn0_of_function_l K ((real.2 x).mp xr)
    have yf := fn0_of_function_l K ((real.2 y).mp yr)
    obtain ⟨f,raw⟩ := gh_play_branch Z pair space yf ((pr y yf).mpr ((neg y).mpr ⟨yr,no⟩))
    obtain ⟨h,hf,zip⟩ := td_zip_exists_l Z pair xf raw.2.1
    obtain ⟨r,rf,dr⟩ := ZF.fseq_compose_l J Z chart.1.1.1 (fn0_function_l K hf)
    exact gh_play_projects_real Z real.1 prod fs
      ((same σ x y f h r sf xf yf raw.2.1 hf (fn0_of_function_l K rf) zip dr ev).mpr raw)

#print axioms gh_martin_lex_dual_actual

#print axioms gh_martin_play_zip_iff
#print axioms gh_martin_lex_dual_chart
end UltimateL.Intro.RankMarker
