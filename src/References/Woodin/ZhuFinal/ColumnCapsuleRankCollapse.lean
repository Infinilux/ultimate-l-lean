import ColumnCapsuleDiagramDown
import UltimateL_WoodinHCJensenDescent
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_relation_cover_l {D R U : M.Domain}
    (hn : Nonempty {x : M.Domain // M.mem x U}) (f : {x : M.Domain // M.mem x D} → (rt_model_l U hn).Domain)
    (onto : Function.Surjective f) (edge : ∀ a b, Rd_entry_d a.val b.val R ↔ M.mem (f a).val (f b).val)
    {n} (φ : Formula 1 n) (closed : φ.FreeClosed) (w : Fin n → {x : M.Domain // M.mem x D})
    (o : (rt_model_l U hn).Domain) :
    Rr_denote_d I D R φ (fun i => (w i).val) ↔ Formula.satisfies ⟨fun i => f (w i),fun _ => o⟩ φ := by
  have all (P : (rt_model_l U hn).Domain → Prop) :
      (∀ a : {x : M.Domain // M.mem x D}, P (f a)) ↔ ∀ x, P x :=
    ⟨fun h x => (onto x).elim fun a ha => ha ▸ h a,fun h a => h (f a)⟩
  induction φ with
  | falsum => exact (Formula.satisfies_falsum_iff _).symm
  | truth => exact (Formula.satisfies_truth_iff _).symm
  | mem s t =>
    obtain ⟨i,rfl⟩ := rt_term_l s closed.1
    obtain ⟨j,rfl⟩ := rt_term_l t closed.2
    rw [Formula.satisfies_mem_iff]
    exact edge (w i) (w j)
  | atom s _ t =>
    obtain_dep ⟨i,hi⟩ := rt_term_l (t 0) (closed 0)
    obtain_dep ⟨j,hj⟩ := rt_term_l (t 1) (closed 1)
    cases s with
    | extensionalEq =>
      rw [Formula.satisfies_atom_extensionalEq_iff]
      simp only [Rr_denote_d,hi,hj,Definitional.Term.eval]
      refine Iff.trans ?_ (all (fun x => M.mem x.val (f (w i)).val ↔ M.mem x.val (f (w j)).val))
      exact ⟨fun h a => (edge a (w i)).symm.trans ((h _ a.property).trans (edge a (w j))),
        fun h a ha => (edge ⟨a,ha⟩ (w i)).trans ((h ⟨a,ha⟩).trans (edge ⟨a,ha⟩ (w j)).symm)⟩
    | subset =>
      rw [Formula.satisfies_atom_subset_iff]
      simp only [Rr_denote_d,hi,hj,Definitional.Term.eval]
      refine Iff.trans ?_ (all (fun x => M.mem x.val (f (w i)).val → M.mem x.val (f (w j)).val))
      exact ⟨fun h a ha => (edge a (w j)).mp (h _ a.property ((edge a (w i)).mpr ha)),
        fun h a ha hb => (edge ⟨a,ha⟩ (w j)).mpr (h ⟨a,ha⟩ ((edge ⟨a,ha⟩ (w i)).mp hb))⟩
  | neg φ ih => exact (not_congr (ih closed w)).trans (Formula.satisfies_neg_iff ..).symm
  | conj φ ψ ih jh => exact (and_congr (ih closed.1 w) (jh closed.2 w)).trans (Formula.satisfies_conj_iff ..).symm
  | disj φ ψ ih jh => exact (or_congr (ih closed.1 w) (jh closed.2 w)).trans (Formula.satisfies_disj_iff ..).symm
  | imp φ ψ ih jh => exact (imp_congr (ih closed.1 w) (jh closed.2 w)).trans (Formula.satisfies_imp_iff ..).symm
  | iff φ ψ ih jh => exact (iff_congr (ih closed.1 w) (jh closed.2 w)).trans (Formula.satisfies_iff_iff ..).symm
  | @existsE n φ ih =>
    refine Iff.trans ?_ (Formula.satisfies_exists_iff ..).symm
    have read (a : {x : M.Domain // M.mem x D}) : Rr_denote_d I D R φ (Fin.cases a.val (fun i => (w i).val)) ↔
        Formula.satisfies ((⟨fun i => f (w i),fun _ => o⟩ : Env (rt_model_l U hn) _).push (f a)) φ := by
      let u : Fin (n+1) → {x : M.Domain // M.mem x D} := Fin.cases a w
      have old : (fun i => (u i).val) = Fin.cases a.val (fun i => (w i).val) :=
        funext (Fin.cases rfl (fun _ => rfl))
      refine ((Iff.of_eq (congrArg (Rr_denote_d I D R φ) old)).symm.trans (ih closed u)).trans ?_
      exact Formula.closed_env_l φ closed (funext (Fin.cases rfl (fun _ => rfl)))
    exact ⟨fun ⟨a,ha,h⟩ => ⟨f ⟨a,ha⟩,(read ⟨a,ha⟩).mp h⟩,fun ⟨x,hx⟩ => by
      obtain ⟨a,rfl⟩ := onto x
      exact ⟨a.val,a.property,(read a).mpr hx⟩⟩
  | @forallE n φ ih =>
    refine Iff.trans ?_ (Formula.satisfies_forall_iff ..).symm
    have read (a : {x : M.Domain // M.mem x D}) : Rr_denote_d I D R φ (Fin.cases a.val (fun i => (w i).val)) ↔
        Formula.satisfies ((⟨fun i => f (w i),fun _ => o⟩ : Env (rt_model_l U hn) _).push (f a)) φ := by
      let u : Fin (n+1) → {x : M.Domain // M.mem x D} := Fin.cases a w
      have old : (fun i => (u i).val) = Fin.cases a.val (fun i => (w i).val) :=
        funext (Fin.cases rfl (fun _ => rfl))
      refine ((Iff.of_eq (congrArg (Rr_denote_d I D R φ) old)).symm.trans (ih closed u)).trans ?_
      exact Formula.closed_env_l φ closed (funext (Fin.cases rfl (fun _ => rfl)))
    exact ⟨fun h x => (onto x).elim fun a ha => ha ▸ (read a).mp (h _ a.property),
      fun h a ha => (read ⟨a,ha⟩).mpr (h (f ⟨a,ha⟩))⟩



include Z in
/-- A true ordinal-valued local rank implies actual set-internal
well-foundedness even for an externally ill-founded ambient model. -/
theorem vp_numeric_relation_wf {w κ D R ρ : M.Domain}
    (dw : M.MemberSubset D w)
    (rf : Fn0_d w κ ρ) (_oκ : M.IsOrdinal κ)
    (strict : ∀i j a b,M.mem i w→M.mem j w→Rd_entry_d i j R→
      Rd_entry_d i a ρ→Rd_entry_d j b ρ→M.mem a b) : Wf_rel_d D R := by
  intro Y sub ⟨i,iy⟩
  let τ : Env M 2 := ⟨fun j=>[Y,ρ].get j,fun _=>Y⟩
  let ψ : UnarySchema 2 := ⟨closedₛ Formula.existsMem (.bound 1) (rd_entry0_m .newest (.bound 1) (.bound 3))⟩
  obtain ⟨C,c⟩ := ZF.separation_exists_d Z ψ τ κ
  have read a : M.mem a C↔M.mem a κ∧∃j,M.mem j Y∧Rd_entry_d j a ρ := by
    simp only [c,ψ,τ,schema_eval,Formula.satisfies_existsMem_iff,rd_entry0_sat_l Z.1]; rfl
  obtain ⟨a,aκ,ia⟩ := rf.2.1 i (dw i (sub i iy))
  obtain ⟨b,bc,min⟩ := KP.mem_minimal_exists_d K ⟨a,(read a).mpr ⟨aκ,i,iy,ia⟩⟩
  obtain ⟨_,j,jy,jb⟩ := (read b).mp bc
  refine ⟨j,jy,fun i' iY ij=>?_⟩
  obtain ⟨a',ak',ia'⟩ := rf.2.1 i' (dw i' (sub i' iY))
  exact min a' ((read a').mpr ⟨ak',i',iY,ia'⟩) (strict i' j a' b (dw i' (sub i' iY)) (dw j (sub j jy)) ij ia' jb)

theorem vp_raw_congr_relation {D R x : M.Domain} :
    Rr_denote_d I D R gh_raw_congr_m (fun _=>x)↔
      ∀a b,M.mem a D→M.mem b D→
      (∀t,M.mem t D→(Rd_entry_d t a R↔Rd_entry_d t b R))→
      ∀p,M.mem p D→Rd_entry_d a p R→Rd_entry_d b p R := by
  change (∀a,M.mem a D→∀b,M.mem b D→
    (∀t,M.mem t D→(Rd_entry_d t a R↔Rd_entry_d t b R))→
    ∀p,M.mem p D→Rd_entry_d a p R→Rd_entry_d b p R)↔_
  exact ⟨fun h a b ad bd=>h a ad b bd,fun h a ad b bd=>h a b ad bd⟩

#print axioms vp_relation_cover_l
#print axioms vp_numeric_relation_wf
#print axioms vp_raw_congr_relation
end UltimateL.RouteCol

