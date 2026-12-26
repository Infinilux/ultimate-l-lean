import ColumnVpHODTruthBetween
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- Objects uniquely definable in the invariant ambient HOD(S,x)
from p-OD parameters are themselves p-OD in the full universe.
This is an exact truth translation via some (not chosen) generator
of d; equality of the hereditary classes was proved, not assumed. -/
theorem vp_hod_unique_od {S w R x d q p : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (so : Ob_d p S) (do' : Ob_d p d)
    {n : Nat} (φ : UnarySchema n) (η : Env (hb_model_l Z q) n)
    (params : ∀i,Ob_d p (η.bound i).val)
    (v : (hb_model_l Z q).Domain)
    (unique : ∀a,φ.denote η a↔a=v) :
    Ob_d p v.val := by
  let slots : Fin (n+1)→Term (n+6) := Fin.cases (.bound 2) (fun i=>.bound ⟨i.val+6,by omega⟩)
  let body : Formula 1 (n+4) :=
    .existsE (.existsE (.conj (.mem (.bound 1) (.bound 3))
      (.conj (relDegree_m (.bound 3) (.bound 4) (.bound 1) (.bound 5))
      (.conj (kpair0_m .newest (.bound 4) (.bound 1))
      (.conj (ha_m false .newest (.bound 2))
        (ha_rel_m false φ.code.erase .newest slots))))))
  have cl : body.FreeClosed := by
    simp only [body,Definitional.Formula.FreeClosed]
    refine ⟨⟨rfl,rfl⟩,relDegree_m_freeClosed _ _ _ _ rfl rfl rfl rfl,kpair0_m_freeClosed _ _ _ rfl rfl rfl,
      ha_closed_l _ _ _ rfl rfl,ha_rel_closed_l false _ φ.code.closed _ _ rfl ?_⟩
    exact Fin.cases rfl (fun _=>rfl)
  let ψ : UnarySchema (n+3) := ⟨closedₛ[cl] body⟩
  let ρ : Env M (n+3) := ⟨Fin.cases R (Fin.cases S (Fin.cases d (fun i=>(η.bound i).val))),fun _=>p⟩
  have ro := baire_is_ob Z (p:=p) real
  apply ob_closed_l Z p ψ ρ (Fin.cases ro (Fin.cases so (Fin.cases do' params)))
  intro z
  let sat (y q' : M.Domain) : Prop :=
    Formula.satisfies (((ρ.push z).push y).push q') (ha_rel_m false φ.code.erase .newest slots)
  have read : ψ.denote ρ z↔∃y q',M.mem y R∧RelDegree R S y d∧KPair_d M q' S y∧Hb_d q' z∧sat y q' := by
    simp only [ψ,body,schema_eval,Formula.satisfies_exists_iff,Formula.satisfies_conj_iff,Formula.satisfies_mem_iff,
      relDegree_sat_l Z,kpair0_sat_l Z.1,ha_sat_l Z.1]
    rfl
  have tr (y q' : M.Domain) (yr : M.mem y R) (dy : RelDegree R S y d) (qp : KPair_d M q' S y)
      (z' : (hb_model_l Z q).Domain) (eq : z'.val=z) :
      sat y q'↔φ.denote η z' := by
    have same := vp_hod_degree_invariant Z real ord xr yr deg dy pair qp
    have conv : sat y q'↔sat y q := vp_hod_rel_truth_between Z (fun a=>(same a).symm) φ.code.erase φ.code.closed
      (((ρ.push z).push y).push q') (((ρ.push z).push y).push q) .newest .newest rfl rfl slots slots
      (Fin.cases rfl (fun i=>rfl))
    have eval : sat y q↔φ.denote η z' := by
      rw [UnarySchema.denote_iff]
      exact ha_rel_sat_l Z false q φ.code.erase φ.code.closed (η.push z')
        (((ρ.push z).push y).push q) .newest slots rfl
        (Fin.cases (by change z=z'.val; exact eq.symm) (fun i=>rfl))
    exact conv.trans eval
  apply read.trans
  constructor
  · rintro ⟨y,q',yr,dy,qp,hz,sat'⟩
    have same := vp_hod_degree_invariant Z real ord xr yr deg dy pair qp
    let z' : (hb_model_l Z q).Domain := ⟨z,(same z).mpr hz⟩
    exact congrArg Subtype.val ((unique z').mp ((tr y q' yr dy qp z' rfl).mp sat'))
  · rintro rfl
    exact ⟨x,q,xr,deg,pair,v.property,(tr x q xr deg pair v rfl).mpr ((unique v).mpr rfl)⟩

#print axioms vp_hod_unique_od
end UltimateL.RouteCol

