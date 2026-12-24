import RouteAFiniteTruth
import YesMetaZFC.Model.SetTheory.Internal.FiniteRecordRelative
import YesMetaZFC.SetTheory.CountableChoice
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
section
variable {n : Nat} (q : UnarySchema n)
noncomputable def padQuery : Formula 1 (n+2) := q.code.erase.rename Fin.castSucc
theorem padQueryClosed : (padQuery q).FreeClosed :=
  (Definitional.Formula.freeClosed_rename ..).mpr q.code.closed
theorem queryRecordSat {d} (ρ : Env M d) (q : UnarySchema n) (C p : Term d) :
    Formula.satisfies ρ (rt_record_in_m (padQuery q) C p) ↔
    Rt_record_in_d (padQuery q) (C.eval ρ) (p.eval ρ) :=
  rt_record_in_sat_l ρ _ C p (padQueryClosed q)
attribute [local simp] rt_record_in_closed_l padQueryClosed
set_predicate QueryRow / queryRow_m (C t y) in M :=
  ⟪∃ p ∈ C, kpair0_sat_l(p,y,t) ∧ queryRecordSat[n,q] (C,p)⟫
set_predicate GoodOp / goodOp_m (R C G) in M :=
  ⟪∀ t ∈ C, ∀ y ∈ C, QueryRow[n,q] (C,t,y) →
    ∃ r ∈ R, ∃ a, ∃ z ∈ C, kpair0_sat_l(a,t,r) ∧ rd_entry0_sat_l(a,z,G) ∧ QueryRow[n,q] (C,t,z)⟫

variable {R C : M.Domain} (tr : M.TransitiveSet C) (rd : Rd_closed_d C)
variable (nc : Nonempty {x // M.mem x C})
local_alias "N" => rt_model_l C nc
include Z tr rd in
theorem query_row_truth (ρ : Env N n) (v : Fin (n+1) → N.Domain)
    {t : M.Domain} (tc : M.mem t C) (y : N.Domain)
    (args : ∀ i, v i.castSucc=ρ.bound i) (tuple : Rt_tuple_d (fun i => (v i).val) t) :
    QueryRow q C t y.val ↔ q.denote ρ y := by
  let a : Fin (n+2) → N.Domain := Fin.cases y v
  have pack {p : M.Domain} (pp : KPair_d M p y.val t) : Rt_tuple_d (fun i => (a i).val) p :=
    ⟨t,pp,tuple⟩
  have read : Formula.satisfies (⟨a,fun _ => a 0⟩ : Env N (n+2)) (padQuery q) ↔ q.denote ρ y := by
    rw [padQuery,Formula.satisfies_rename]
    apply (Formula.closed_env_l _ q.code.closed (η := ρ.push y) ?_).trans (UnarySchema.denote_iff q ρ y).symm
    exact funext (Fin.cases rfl args)
  constructor
  · rintro ⟨p,_,pp,h⟩
    obtain ⟨_,a',hp,ht⟩ := (rt_record_in_read_l Z.1 _ (padQueryClosed q) tr nc).mp h
    have eq := rt_env_inj_l hp (pack pp)
    subst a'
    exact read.mp ht
  · intro h
    obtain ⟨p,pp⟩ := J.total y.val t
    have pc := rd .opair y.val t y.val y.property tc y.property p (rd_opair_value_l K.1 pp)
    exact ⟨p,pc,pp,(rt_record_in_read_l Z.1 _ (padQueryClosed q) tr nc).mpr
      ⟨pc,a,pack pp,read.mpr h⟩⟩

include Z tr rd in
/-- First-order, uniform in the varying transitive rudimentary cell:
the source's actual response condition, not an external satisfaction oracle. -/
theorem good_iff_responds {G : M.Domain} :
    GoodOp q R C G ↔ Responds (R := R) nc q G := by
  constructor
  · intro good ρ v t tc hargs ht ⟨y,hy⟩
    obtain ⟨r,rr,a,z,zc,pa,az,hz⟩ := good t tc y.val y.property
      ((query_row_truth Z q tr rd nc ρ v tc y hargs ht).mpr hy)
    exact ⟨r,a,⟨z,zc⟩,rr,pa,az,(query_row_truth Z q tr rd nc ρ v tc ⟨z,zc⟩ hargs ht).mp hz⟩
  · intro resp t tc y yc hit
    obtain ⟨p,_,pp,h⟩ := hit
    obtain ⟨_,a,hp,_⟩ := (rt_record_in_read_l Z.1 _ (padQueryClosed q) tr nc).mp h
    obtain ⟨t',pa,tu⟩ := hp
    obtain ⟨ye,te⟩ := kpair_injective_l M pa pp
    let v : Fin (n+1) → N.Domain := fun i => a i.succ
    let ρ : Env N n := ⟨fun i => v i.castSucc, fun _ => ⟨y,yc⟩⟩
    have code : Rt_tuple_d (fun i => (v i).val) t := te ▸ tu
    have full : QueryRow q C t y := ⟨p, (rt_record_in_read_l Z.1 _ (padQueryClosed q) tr nc).mp h |>.1,pp,h⟩
    have hy := (query_row_truth Z q tr rd nc ρ v tc ⟨y,yc⟩ (fun _ => rfl) code).mp full
    obtain ⟨r,b,z,rr,pb,bz,hz⟩ := resp ρ v t tc (fun _ => rfl) code ⟨⟨y,yc⟩,hy⟩
    exact ⟨r,rr,b,z.val,z.property,pb,bz,(query_row_truth Z q tr rd nc ρ v tc z (fun _ => rfl) code).mpr hz⟩
set_predicate ScopedTask / scopedTask_m (C R G) in M using J, Z.1 :=
  ⟪∃ B, Formula.satisfies_isCartesianProduct_iff(B,C,R) ∧ Fn0_d(B,C,G) ∧ GoodOp[n,q] (R,C,G)⟫

set_predicate SelectTask / selectTask_m (U R Cs i G) in M using Z, J, Z.1 :=
  ⟪∃ C ∈ U, rd_entry0_sat_l(i,C,Cs) ∧ ScopedTask[n,q] (C,R,G)⟫

/-- One actual N-internal table of operators for this syntactic query
over all of its countably many cells. Local existence is all that is
needed; it does not assume an existing blockwise choice function. -/
theorem select_responses {w U R Cs : M.Domain} (hw : M.IsOmega w)
    (dc : Dc_d J w) (cs : M.IsSetFunctionFromTo J Cs w U)
    (witness : ∀ i, M.mem i w → ∀ C, Rd_entry_d i C Cs →
      ∃ (nc : Nonempty {y // M.mem y C}), M.TransitiveSet C ∧ Rd_closed_d C ∧
       ∃ G, M.mem G U ∧ (∀ B, M.IsCartesianProduct J B C R → M.IsSetFunctionFromTo J G B C) ∧
         Responds (R := R) nc q G) :
    ∃ L, M.IsSetFunctionFromTo J L w U ∧ ∀ i C G, Rd_entry_d i C Cs → Rd_entry_d i G L →
      (∀ B, M.IsCartesianProduct J B C R → M.IsSetFunctionFromTo J G B C) ∧
      ∀ nc : Nonempty {y // M.mem y C}, Responds (R := R) nc q G := by
  let φ : BinarySchema 3 := ⟨closedₛ selectTask_m q (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let e : Env M 3 := ⟨fun i => [U,R,Cs].get i, fun _ => U⟩
  have read i G : φ.denote e i G ↔ SelectTask Z q U R Cs i G := by
    simp only [schema_eval, φ,selectTask_sat_l Z]; rfl
  have someG i (iw : M.mem i w) : ∃ G, M.mem G U ∧ φ.denote e i G := by
    obtain ⟨C,cu,ic⟩ := cs.2.2 i iw
    obtain ⟨nc,tc,rc,G,gu,typed,op⟩ := witness i iw C ic
    obtain ⟨B,bp⟩ := ZF.exists_cartesianProduct Z J C R
    exact ⟨G,gu,(read i G).mpr ⟨C,cu,ic,B,bp,fn0_of_function_l K (typed B bp),
      (good_iff_responds Z q tc rc nc).mpr op⟩⟩
  obtain ⟨L,lf,row⟩ := dc_uniformize_formula_l Z φ e hw dc someG
  have lf' := fn0_function_l K lf
  refine ⟨L,lf',?_⟩
  intro i C G ic ig
  obtain ⟨C',_,ic',B,bp,fn,good⟩ := (read i G).mp (row i G ig)
  obtain rfl := cs.1.2 i C C' ic ic'
  obtain ⟨nc,tc,rc,_⟩ := witness i (lf'.input_mem_of_pairMember ig) C ic
  refine ⟨fun B' bp' => ?_,fun nc' => (good_iff_responds Z q tc rc nc').mp good⟩
  have eq := Z.1.eq_of_same_members B B' (fun p => (bp p).trans (bp' p).symm)
  exact eq ▸ (fn0_function_l K fn)

#print axioms query_row_truth
#print axioms good_iff_responds
#print axioms select_responses
end
end UltimateL.RouteA
