import ColumnVpRankCanonicalOD
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1600000

theorem vp_growing_chart_unique {B P θ F F' : M.Domain}
    (one : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ)
    (two : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F' θ) : F=F' := by
  let ρ := vp_grow_env B P
  have total : M.IsClassFunctionOnTransfiniteSequences I (vp_grow_op.denote ρ) := by
    rintro A ⟨a,oa,af,ad⟩
    obtain ⟨Y,step⟩ := vp_grow_step_total Z (B:=B) (P:=P) ad
    exact ⟨Y,(vp_grow_op_read Z B P A Y).mpr step,fun Y' other=>
      vp_grow_step_unique Z ((vp_grow_op_read Z B P A Y').mp other) step⟩
  have conv (F : M.Domain) (rec : M.IsRecursiveSequence I (VpGrowStep (M:=M) B P) F θ) :
      M.IsRecursiveSequence I (vp_grow_op.denote ρ) F θ := by
    exact ⟨rec.1,fun a aθ Y aY=>by
      obtain ⟨G,gr,step⟩ := rec.2 a aθ Y aY
      exact ⟨G,gr,(vp_grow_op_read Z B P G Y).mpr step⟩⟩
  exact ZF.recursiveSequence_unique Z I ρ vp_grow_op total (conv F one) (conv F' two)

theorem vp_hod_rank_chart_od {S w R x d q p : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (so : Ob_d p S) (do' : Ob_d p d)
    {B P θ F : (hb_model_l Z q).Domain}
    (bo : Ob_d p B.val) (po : Ob_d p P.val) (θo : Ob_d p θ.val)
    (rec : (hb_model_l Z q).IsRecursiveSequence
      (kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))) (VpGrowStep (M:=hb_model_l Z q) B P) F θ) :
    Ob_d p F.val := by
  let N := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let J := kp_pair_l (ZF.modelsKP W)
  let pars : TermVector 2 4 := TermVector.ofFn (Fin.cases (.bound 1) (fun _=>.bound 2))
  let φ : UnarySchema 3 := ⟨closedₛ[by apply Formula.isRecursiveSequence_freeClosed <;> first | rfl | exact vp_grow_op.code.closed | intro i; simp [pars]; exact Fin.cases rfl (fun _=>rfl) i] Formula.isRecursiveSequence kpair_convention_l vp_grow_op pars .newest (.bound 3)⟩
  let ρ : Env N 3 := ⟨fun i=>[B,P,θ].get i,fun _=>B⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' φ ρ
    (Fin.cases bo (Fin.cases po (Fin.cases θo (fun i=>i.elim0)))) F
  intro G
  have read : φ.denote ρ G ↔ N.IsRecursiveSequence J (VpGrowStep (M:=N) B P) G θ := by
    simp only [φ,ρ,schema_eval,Formula.satisfies_isRecursiveSequence_iff J W.1]
    have eq : pars.evalEnv (ρ.push G) = vp_grow_env B P := by
      change (⟨fun i=>(pars.get i).eval (ρ.push G),fun _=>B⟩ : Env N 2) = ⟨Fin.cases B (fun _=>P),fun _=>B⟩
      apply congrArg (fun f : Fin 2→N.Domain => (⟨f,fun _=>B⟩ : Env N 2))
      funext i
      simp [pars]
      exact Fin.cases rfl (fun _=>rfl) i
    rw [eq]
    constructor
    · intro h
      exact ⟨h.1,fun a aθ Y aY=>by
        obtain ⟨H,hr,step⟩ := h.2 a aθ Y aY
        exact ⟨H,hr,(vp_grow_op_read W B P H Y).mp step⟩⟩
    · intro h
      exact ⟨h.1,fun a aθ Y aY=>by
        obtain ⟨H,hr,step⟩ := h.2 a aθ Y aY
        exact ⟨H,hr,(vp_grow_op_read W B P H Y).mpr step⟩⟩
  exact read.trans ⟨fun h=>vp_growing_chart_unique W h rec,fun e=>e.symm ▸ rec⟩

set_predicate VpGrowUnion / vpGrowUnion_m (F D) in M :=
  ⟪∀x,x∈D ↔ ∃a Y,rd_entry0_sat_l(a,Y,F)∧x∈Y⟫

theorem vp_hod_rank_union_od {S w R x d q p : M.Domain}
    (real : Baire_d I w R) (ord : ∀a,M.mem a S→M.IsOrdinal a)
    (xr : M.mem x R) (deg : RelDegree R S x d) (pair : KPair_d M q S x)
    (so : Ob_d p S) (do' : Ob_d p d)
    {F D : (hb_model_l Z q).Domain}
    (fo : Ob_d p F.val)
    (read : ∀x,(hb_model_l Z q).mem x D↔∃a Y,Rd_entry_d a Y F∧(hb_model_l Z q).mem x Y) :
    Ob_d p D.val := by
  let N := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let φ : UnarySchema 1 := ⟨closedₛ vpGrowUnion_m (.bound 1) .newest⟩
  let ρ : Env N 1 := ⟨fun _=>F,fun _=>F⟩
  apply vp_hod_unique_od Z real ord xr deg pair so do' φ ρ (fun _=>fo) D
  intro B
  have same : φ.denote ρ B↔(∀x,N.mem x B↔∃a Y,Rd_entry_d a Y F∧N.mem x Y) := by
    simp only [φ,ρ,schema_eval,vpGrowUnion_sat_l W.1]; rfl
  exact same.trans ⟨fun h=>W.1.eq_of_same_members _ _ fun x=>(h x).trans (read x).symm,fun e=>e.symm ▸ read⟩

#print axioms vp_hod_rank_chart_od
#print axioms vp_hod_rank_union_od
end UltimateL.RouteCol
