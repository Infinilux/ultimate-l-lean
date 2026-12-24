import UltimateL_WoodinGHSteelAlignedSymmetric
import YesMetaZFC.Model.Forcing.Collapse.ProductTruthPrefix

/-! A new-derived-model predicate defined in the symmetric extension
from finite-prefix names and the entire canonical real set has a literal
restriction in the corresponding stage. No Hom property is assumed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

/-- The name is constructed before choosing a generic: for each
nice real-name in the actual stage pool, include precisely the prefix
conditions forcing the indicated full-product statement. -/
private noncomputable def ghNewStageRename (k : Nat) : Fin (k+5) → Fin (k+5) :=
  Fin.cases 0 (Fin.cases 2 (Fin.cases 3 (Fin.cases 4 (Fin.cases 1 (fun i => i.succ.succ.succ.succ.succ)))))

private noncomputable def ghNewStageSchema {k : Nat} (φ : Formula 1 (k+1))
    (hc : φ.FreeClosed) : BinarySchema (k+3) :=
  ⟨Definitional.ClosedFormula.of_open
    ((force_code_m φ).rename (ghNewStageRename k))
    ((Definitional.Formula.freeClosed_rename ..).mpr (force_code_closed_l φ hc))⟩

private theorem gh_new_stage_schema {k : Nat} (φ : Formula 1 (k+1)) (hc : φ.FreeClosed)
    (ρ : Env M k) (P R s p : M.Domain) :
    (ghNewStageSchema φ hc).denote (((ρ.push P).push R).push P) s p ↔
      Forces_d M P R P φ (ρ.push s) p := by
  have eq : (((((ρ.push P).push R).push P).push s).push p).reindex (ghNewStageRename k) =
      fenv_l (ρ.push s) P R P p := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))),rfl⟩
  simp only [ghNewStageSchema,schema_eval,Formula.satisfies_rename,eq,Forces_d,Code_d]

/-- For one fixed formula (which may express that a definable set is an
AD+ witness), form an actual prefix-forcing name for its real-section.
This uses the canonical symmetric-real name's tail homogeneity and the
actual pool of nice names for all reals of the prefix extension. -/
theorem gh_new_stage_section {w A P R r n C S b W d : M.Domain}
    (hw : M.IsOmega w) (fa : M.IsSetFunctionFromTo I A w W)
    (product : Fp_product_d Z w A P R)
    (name : Rp_name_d Z w A P r)
    (hn : M.mem n w) (stage : Fp_stage_d Z w A n C S b)
    (realName : Rn_d I C S b w d)
    {G : M.Domain → Prop} (generic : Generic_d M P R P G)
    {k : Nat} (φ : Formula 1 (k+1)) (hc : φ.FreeClosed)
    (ρ : Env M k) (params : ∀ i, ρ.bound i = r ∨ Name_d M C (ρ.bound i))
    (η : Env (extension_l M Z P R P G) k)
    (values : ∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) :
    let E := extension_l M Z P R P G
    let H := fun p => M.mem p C ∧ G p
    let D := extension_l M Z C S C H
    ∃ e : FullMap D E, ∃ D₀ X : D.Domain, ∃ D₁ X₁ : E.Domain,
      Qval_d M C S C H d D₀ ∧ Qval_d M P R P G d D₁ ∧ e.map D₀ = D₁ ∧
      e.map X = X₁ ∧ D.MemberSubset X D₀ ∧
      (∀ y, E.mem y X₁ ↔ E.mem y D₁ ∧ Formula.satisfies (η.push y) φ) := by
  dsimp only
  let E := extension_l M Z P R P G
  let H := fun p => M.mem p C ∧ G p
  let D := extension_l M Z C S C H
  have O := product.order_l Z
  obtain_dep ⟨small,j,ji,jf,keep,base⟩ := stage.stage.extension_l Z product hw hn fa generic
  let e : FullMap D E := ⟨j,ji,jf⟩
  have OD := stage.stage.order_l Z
  have ZE := preserves_zf_l O Z generic
  have ZD := preserves_zf_l OD Z small
  obtain ⟨Q,t,U,data⟩ := realName
  have nb := stage.member
  have sub : M.MemberSubset C P := fun p hp => ((stage.stage.product_read_l Z product hn).1 p).mp hp |>.1
  obtain ⟨D₀,d₀⟩ := name_value_l (R := S) (z := C) (U := H) data.name
  let D₁ := j D₀
  have d₁ := keep D₀ d d₀
  obtain ⟨σ,ns,_,entries⟩ := name_comp_l M Z (ghNewStageSchema φ hc)
    (((ρ.push P).push R).push P) C U (fun s su => data.pool.name_l Z nb su)
  obtain ⟨Y,yv⟩ := name_value_l (R := S) (z := C) (U := H) ns
  let Y' := j Y
  have yv' := keep Y σ yv
  have char {y : D.Domain} (yd : D.mem y D₀) : D.mem y Y ↔ Formula.satisfies (η.push (j y)) φ := by
    constructor
    · intro yy
      obtain ⟨τ,p,tp,pg,vy⟩ := (qval_mem_l OD Z small yv).mp yy
      obtain ⟨tu,pc,forced⟩ := (entries τ p).mp tp
      exact (name.prefix_truth_l Z hw fa product stage hn generic φ hc (ρ.push τ)
        (Fin.cases (Or.inr (data.pool.name_l Z nb tu)) params) (η.push (j y))
        (Fin.cases (keep y τ vy) values)).mpr ⟨p,pc,pg.2,(gh_new_stage_schema φ hc ρ P R τ p).mp forced⟩
    · intro yes
      obtain ⟨τ,b',tb,bg,vy⟩ := (qval_mem_l OD Z small d₀).mp yd
      obtain ⟨tu,bc,_⟩ := (data.entries τ b').mp tb
      obtain ⟨p,pc,pg,forced⟩ := (name.prefix_truth_l Z hw fa product stage hn generic φ hc (ρ.push τ)
        (Fin.cases (Or.inr (data.pool.name_l Z nb tu)) params) (η.push (j y))
        (Fin.cases (keep y τ vy) values)).mp yes
      exact (qval_mem_l OD Z small yv).mpr ⟨τ,p,(entries τ p).mpr ⟨tu,pc,(gh_new_stage_schema φ hc ρ P R τ p).mpr forced⟩,⟨pc,pg⟩,vy⟩
  obtainₛ X,xx := ⟪y ∈ D₀ | y ∈ Y⟫ via₀ ZF.modelsKP ZD
  refine ⟨e,D₀,X,D₁,j X,d₀,d₁,rfl,rfl,fun y yx => ((xx y).mp yx).1,fun u => ?_⟩
  constructor
  · intro ux
    obtain ⟨y,yx,rfl⟩ := (jf X u).mp ux
    have hit := (xx y).mp yx
    exact ⟨(jf D₀ _).mpr ⟨y,hit.1,rfl⟩,(char hit.1).mp hit.2⟩
  · rintro ⟨ud,hit⟩
    obtain ⟨y,yd,rfl⟩ := (jf D₀ u).mp ud
    exact (jf X _).mpr ⟨y,(xx y).mpr ⟨yd,(char yd).mpr hit⟩,rfl⟩

#print axioms gh_new_stage_section

/-- A genuine fixed name for the whole section: the code includes the
original stage-real name's membership guarantee. -/
private noncomputable def ghNewSectionRename (k : Nat) : Fin (k+5) → Fin (k+7) :=
  Fin.cases 0 (Fin.cases 4 (Fin.cases 5 (Fin.cases 6 (Fin.cases 1
    (fun i => i.succ.succ.succ.succ.succ.succ.succ)))))

private noncomputable def ghNewSectionSchema {k : Nat} (φ : Formula 1 (k+1))
    (hc : φ.FreeClosed) : BinarySchema (k+5) :=
  ⟨Definitional.ClosedFormula.of_open
    (.conj ((force_code_m φ).rename (ghNewSectionRename k))
      (.existsE (.conj (entry_m (.bound 2) .newest (.bound 3))
        (entry_m (.bound 1) .newest (.bound 4)))))
    ⟨(Definitional.Formula.freeClosed_rename ..).mpr (force_code_closed_l φ hc),
      ⟨entry_m_freeClosed _ _ _ rfl rfl rfl,entry_m_freeClosed _ _ _ rfl rfl rfl⟩⟩⟩

include Z in
private theorem gh_new_section_schema {k : Nat} (φ : Formula 1 (k+1)) (hc : φ.FreeClosed)
    (ρ : Env M k) (P R S d s p : M.Domain) :
    (ghNewSectionSchema φ hc).denote (((((ρ.push P).push R).push P).push S).push d) s p ↔
      Forces_d M P R P φ (ρ.push s) p ∧ ∃ q, Entry_d M s q d ∧ Entry_d M p q S := by
  have eq : (((((((ρ.push P).push R).push P).push S).push d).push s).push p).reindex (ghNewSectionRename k) =
      fenv_l (ρ.push s) P R P p := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun _ => rfl)))))),rfl⟩
  simp only [ghNewSectionSchema,schema_eval,Formula.satisfies_conj_iff,Formula.satisfies_rename,eq,
    Forces_d,Code_d,Formula.satisfies_exists_iff,entry_sat_l M Z.1]
  rfl

/-- One and the same actual name works uniformly in every generic
having the specified prefix support, not only the source generic. -/
theorem gh_new_stage_section_read_graph {w A P R r n C S b W d : M.Domain}
    (hw : M.IsOmega w) (fa : M.IsSetFunctionFromTo I A w W)
    (product : Fp_product_d Z w A P R) (name : Rp_name_d Z w A P r)
    (hn : M.mem n w) (stage : Fp_stage_d Z w A n C S b)
    {Q t U σ : M.Domain} (data : Rn_data_d I C S b w Q t U d)
    {k : Nat} (φ : Formula 1 (k+1)) (hc : φ.FreeClosed)
    (ρ : Env M k) (params : ∀ i, ρ.bound i = r ∨ Name_d M C (ρ.bound i))
    (rows : ∀ s p, Entry_d M s p σ ↔ M.mem s U ∧ M.mem p C ∧
      Forces_d M P R P φ (ρ.push s) p ∧ ∃ q, Entry_d M s q d ∧ Entry_d M p q S) :
      ∀ (G : M.Domain → Prop), Generic_d M P R P G →
        ∀ (η : Env (extension_l M Z P R P G) k),
        (∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) →
        ∀ X Y : (extension_l M Z P R P G).Domain,
        Qval_d M P R P G d Y → Qval_d M P R P G σ X →
        ∀ y, (extension_l M Z P R P G).mem y X ↔
          (extension_l M Z P R P G).mem y Y ∧ Formula.satisfies (η.push y) φ := by
  have nb := stage.member
  have sub : M.MemberSubset C P := fun p hp => ((stage.stage.product_read_l Z product hn).1 p).mp hp |>.1
  have O := product.order_l Z
  intro G generic η values X Y dy sx y
  obtain_dep ⟨small,j,ji,jf,keep,base⟩ := stage.stage.extension_l Z product hw hn fa generic
  constructor
  · intro xy
    obtain ⟨τ,p,tp,pg,vy⟩ := (qval_mem_l O Z generic sx).mp xy
    obtain ⟨tu,pc,fp,q,tq,pq⟩ := (rows τ p).mp tp
    have hq := (stage.stage.product_read_l Z product hn).2 p q |>.mp pq
    exact ⟨(qval_mem_l O Z generic dy).mpr ⟨τ,q,tq,generic.upward p q pg (sub _ hq.2.1) hq.2.2,vy⟩,
      (name.prefix_truth_l Z hw fa product stage hn generic φ hc (ρ.push τ)
        (Fin.cases (Or.inr (data.pool.name_l Z nb tu)) params) (η.push y)
        (Fin.cases vy values)).mpr ⟨p,pc,pg,fp⟩⟩
  · rintro ⟨yd,yes⟩
    obtain ⟨τ,q,tq,qg,vy⟩ := (qval_mem_l O Z generic dy).mp yd
    obtain ⟨tu,qc,_⟩ := (data.entries τ q).mp tq
    obtain ⟨p,pc,pg,forced⟩ := (name.prefix_truth_l Z hw fa product stage hn generic φ hc (ρ.push τ)
      (Fin.cases (Or.inr (data.pool.name_l Z nb tu)) params) (η.push y)
      (Fin.cases vy values)).mp yes
    obtain ⟨a,ag,ap,aq⟩ := small.directed p q ⟨pc,pg⟩ ⟨qc,qg⟩
    have ap' := ((stage.stage.product_read_l Z product hn).2 a p).mp ap
    have allNames : ∀ i, Name_d M P ((ρ.push τ).bound i) := Fin.cases
      (name_conditions_mono_l sub (data.pool.name_l Z nb tu))
      (fun i => (params i).elim (fun eq => eq.symm ▸ name.name) (name_conditions_mono_l sub))
    have regular := forces_closed_regular_l O Z φ hc (ρ.push τ) allNames
    have fa' := regular.1 p a (sub _ pc) ⟨sub _ ag.1,(generic.proper a ag.2).2,ap'.2.2⟩ forced
    exact (qval_mem_l O Z generic sx).mpr
      ⟨τ,a,(rows τ a).mpr ⟨tu,ag.1,fa',q,tq,aq⟩,ag.2,vy⟩


/-- One and the same actual name works uniformly in every generic
having the specified prefix support, not only the source generic. -/
theorem gh_new_stage_section_name {w A P R r n C S b W d : M.Domain}
    (hw : M.IsOmega w) (fa : M.IsSetFunctionFromTo I A w W)
    (product : Fp_product_d Z w A P R) (name : Rp_name_d Z w A P r)
    (hn : M.mem n w) (stage : Fp_stage_d Z w A n C S b)
    (realName : Rn_d I C S b w d)
    {k : Nat} (φ : Formula 1 (k+1)) (hc : φ.FreeClosed)
    (ρ : Env M k) (params : ∀ i, ρ.bound i = r ∨ Name_d M C (ρ.bound i)) :
    ∃ σ, Name_d M C σ ∧
      ∀ (G : M.Domain → Prop), Generic_d M P R P G →
        ∀ (η : Env (extension_l M Z P R P G) k),
        (∀ i, Qval_d M P R P G (ρ.bound i) (η.bound i)) →
        ∀ X Y : (extension_l M Z P R P G).Domain,
        Qval_d M P R P G d Y → Qval_d M P R P G σ X →
        ∀ y, (extension_l M Z P R P G).mem y X ↔
          (extension_l M Z P R P G).mem y Y ∧ Formula.satisfies (η.push y) φ := by
  obtain ⟨Q,t,U,data⟩ := realName
  have nb := stage.member
  obtain ⟨σ,ns,_,entries⟩ := name_comp_l M Z (ghNewSectionSchema φ hc)
    (((((ρ.push P).push R).push P).push S).push d) C U (fun s su => data.pool.name_l Z nb su)
  refine ⟨σ,ns,gh_new_stage_section_read_graph Z hw fa product name hn stage data φ hc ρ params
    (fun s p => (entries s p).trans (and_congr Iff.rfl (and_congr Iff.rfl
      (gh_new_section_schema Z φ hc ρ P R S d s p))))⟩

#print axioms gh_new_stage_section_read_graph
#print axioms gh_new_stage_section_name


/-- Native uniqueness of the actual section-name graph. This is
equivalent to a single set-theoretic formula, allowing elementary
embeddings to transport the code itself. -/
private theorem gh_new_stage_name_graph_unique {k : Nat}
    (φ : Formula 1 (k+1)) (hc : φ.FreeClosed)
    (ρ : Env M k) {P R S d C U σ τ : M.Domain}
    (relσ : M.IsSetRelation I σ) (relτ : M.IsSetRelation I τ)
    (rowsσ : ∀ s p, Entry_d M s p σ ↔ M.mem s U ∧ M.mem p C ∧
      (ghNewSectionSchema φ hc).denote (((((ρ.push P).push R).push P).push S).push d) s p)
    (rowsτ : ∀ s p, Entry_d M s p τ ↔ M.mem s U ∧ M.mem p C ∧
      (ghNewSectionSchema φ hc).denote (((((ρ.push P).push R).push P).push S).push d) s p) :
    σ = τ := relσ.eq_of_pairMember_iff Z.1 relτ (fun s p => (rowsσ s p).trans (rowsτ s p).symm)

/-- The canonical section name has a defining equation in the ground,
not merely its metalevel uniqueness after evaluating a generic. -/
theorem gh_new_stage_name_graph {k : Nat}
    (φ : Formula 1 (k+1)) (hc : φ.FreeClosed)
    (ρ : Env M k) {P R S d C U : M.Domain} (h : ∀ s, M.mem s U → Name_d M C s) :
    ∃ σ, Name_d M C σ ∧ M.IsSetRelation I σ ∧
      (∀ s p, Entry_d M s p σ ↔ M.mem s U ∧ M.mem p C ∧
        Forces_d M P R P φ (ρ.push s) p ∧ ∃ q, Entry_d M s q d ∧ Entry_d M p q S) ∧
      ∀ τ, M.IsSetRelation I τ →
        (∀ s p, Entry_d M s p τ ↔ M.mem s U ∧ M.mem p C ∧
          Forces_d M P R P φ (ρ.push s) p ∧ ∃ q, Entry_d M s q d ∧ Entry_d M p q S) → σ = τ := by
  obtain ⟨σ,ns,_,entries⟩ := name_comp_l M Z (ghNewSectionSchema φ hc)
    (((((ρ.push P).push R).push P).push S).push d) C U h
  have relσ : M.IsSetRelation I σ := by
    intro p hp
    obtain ⟨s,b,sb,_,_⟩ := (name_unfold_l M (name_ops_l M Z) C σ).mp ns p hp
    exact ⟨s,b,sb⟩
  refine ⟨σ,ns,relσ,fun s p => (entries s p).trans
    (and_congr Iff.rfl (and_congr Iff.rfl (by simpa only [schema_eval] using gh_new_section_schema Z φ hc ρ P R S d s p))),fun τ rt rows => ?_⟩
  exact gh_new_stage_name_graph_unique Z φ hc ρ relσ rt entries (fun s p =>
    (rows s p).trans (and_congr Iff.rfl (and_congr Iff.rfl (gh_new_section_schema Z φ hc ρ P R S d s p).symm)))

#print axioms gh_new_stage_name_graph


private noncomputable def ghNewStageGraphRename (k : Nat) : Fin (k+7) → Fin (k+10) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ.succ))

private noncomputable def ghNewStageGraphFormula {k : Nat}
    (φ : Formula 1 (k+1)) (hc : φ.FreeClosed) : Formula 1 (k+8) :=
  .forallE (.forallE (.iff (entry_m (.bound 1) .newest (.bound 2))
    (.conj (.mem (.bound 1) (.bound 3))
      (.conj (.mem .newest (.bound 4))
        ((ghNewSectionSchema φ hc).code.erase.rename (ghNewStageGraphRename k))))))

private theorem gh_new_stage_graph_closed {k : Nat} (φ : Formula 1 (k+1)) (hc : φ.FreeClosed) :
    (ghNewStageGraphFormula φ hc).FreeClosed :=
  ⟨entry_m_freeClosed _ _ _ rfl rfl rfl,
    ⟨⟨rfl,rfl⟩,⟨⟨rfl,rfl⟩,(Definitional.Formula.freeClosed_rename ..).mpr (ghNewSectionSchema φ hc).code.closed⟩⟩⟩

include Z in
private theorem gh_new_stage_graph_read {k : Nat}
    (φ : Formula 1 (k+1)) (hc : φ.FreeClosed) (ρ : Env M k)
    (P R S d C U σ : M.Domain) :
    Formula.satisfies ((((((((ρ.push P).push R).push P).push S).push d).push C).push U).push σ)
      (ghNewStageGraphFormula φ hc) ↔
    ∀ s p, Entry_d M s p σ ↔ M.mem s U ∧ M.mem p C ∧
      Forces_d M P R P φ (ρ.push s) p ∧ ∃ q, Entry_d M s q d ∧ Entry_d M p q S := by
  simp only [ghNewStageGraphFormula,Formula.satisfies_forall_iff,Formula.satisfies_iff_iff,
    Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,entry_sat_l M Z.1,Formula.satisfies_rename]
  apply forall_congr' fun s => forall_congr' fun p => ?_
  change (Entry_d M s p σ ↔ M.mem s U ∧ M.mem p C ∧
    Formula.satisfies _ (ghNewSectionSchema φ hc).code.erase) ↔ _
  have eq : ((((((((((ρ.push P).push R).push P).push S).push d).push C).push U).push σ).push s).push p).reindex (ghNewStageGraphRename k) =
      (((((((ρ.push P).push R).push P).push S).push d).push s).push p) := by
    rw [Env.mk.injEq]
    exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun _ => rfl))),rfl⟩
  rw [eq]
  exact iff_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (by simpa only [schema_eval] using gh_new_section_schema Z φ hc ρ P R S d s p)))

set_option maxHeartbeats 2000000 in
include Z in
/-- Transport the exact defining graph of the section name by a
genuine elementary embedding, including all new target names and
conditions. This is stronger than rowwise preservation on old inputs. -/
theorem gh_new_stage_name_graph_image {N : Structure.{u}} (Z' : N.Models ZF)
    (e : M.Domain → N.Domain) (elem : Pe_d e)
    {k : Nat} (φ : Formula 1 (k+1)) (hc : φ.FreeClosed) (ρ : Env M k)
    {P R S d C U σ : M.Domain}
    (rows : ∀ s p, Entry_d M s p σ ↔ M.mem s U ∧ M.mem p C ∧
      Forces_d M P R P φ (ρ.push s) p ∧ ∃ q, Entry_d M s q d ∧ Entry_d M p q S) :
    ∀ s p, Entry_d N s p (e σ) ↔ N.mem s (e U) ∧ N.mem p (e C) ∧
      Forces_d N (e P) (e R) (e P) φ ((image_env_l e ρ).push s) p ∧
      ∃ q, Entry_d N s q (e d) ∧ Entry_d N p q (e S) := by
  have h := (gh_new_stage_graph_read Z φ hc ρ P R S d C U σ).mpr rows
  let v := ((((((((ρ.push P).push R).push P).push S).push d).push C).push U).push σ)
  have move := (elem (ghNewStageGraphFormula φ hc) (gh_new_stage_graph_closed φ hc) v).mp h
  apply (gh_new_stage_graph_read Z' φ hc (image_env_l e ρ) (e P) (e R) (e S) (e d) (e C) (e U) (e σ)).mp
  simpa only [v,image_env_push_l] using move

#print axioms gh_new_stage_name_graph_image

end UltimateL.Intro.RankMarker
