import ColumnVpPrikryCanonical
import ColumnPrikryAllBits
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.HODSeat.UBScaleSource YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate PrikryPureVote / prikryPureVote_m (w F X U P L b τ t C i) in M using Z,Z.1,J :=
  ⟪∃ V,MathiasTree(w,F,X,U,t,V)∧V⊆C∧∃ q a,kpair0_sat_l(q,t,V)∧Check_d(b,i,a)∧Mem_force_d(P,L,P,q,a,τ)⟫
set_predicate PrikryPureVoteSet / prikryPureVoteSet_m (w F X U P L b τ t C α Y) in M using Z,Z.1,J :=
  ⟪∀ i,i∈Y↔i∈α∧PrikryPureVote(w,F,X,U,P,L,b,τ,t,C,i)⟫

include Z in
theorem prikry_pure_vote_od {w F X U P L b τ t C α O : M.Domain}
    (ow : Ob_d O w) (of' : Ob_d O F) (ox : Ob_d O X) (ou : Ob_d O U)
    (op : Ob_d O P) (ol : Ob_d O L) (ob : Ob_d O b) (ot : Ob_d O τ)
    (os : Ob_d O t) (oc : Ob_d O C) (oa : Ob_d O α) :
    ∃Y,Ob_d O Y∧PrikryPureVoteSet Z w F X U P L b τ t C α Y := by
  obtainₛ Y,yr := ⟪i∈α | PrikryPureVote(w,F,X,U,P,L,b,τ,t,C,i)⟫
  refine ⟨Y,?_,yr⟩
  let φ : UnarySchema 11 := ⟨closedₛ prikryPureVoteSet_m (.bound 1) (.bound 2) (.bound 3) (.bound 4)
    (.bound 5) (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) .newest⟩
  let ρ : Env M 11 := ⟨fun i=>[w,F,X,U,P,L,b,τ,t,C,α].get i,fun _=>O⟩
  apply ob_closed_l Z O φ ρ (Fin.cases ow (Fin.cases of' (Fin.cases ox (Fin.cases ou (Fin.cases op
    (Fin.cases ol (Fin.cases ob (Fin.cases ot (Fin.cases os (Fin.cases oc (Fin.cases oa (fun i=>i.elim0))))))))))))
  intro A
  have rd : φ.denote ρ A↔PrikryPureVoteSet Z w F X U P L b τ t C α A := by
    simp only [φ,schema_eval,prikryPureVoteSet_sat_l Z]
    rfl
  exact rd.trans ⟨fun h=>Z.1.eq_of_same_members _ _ (fun i=>(h i).trans (yr i).symm),fun eq=>eq.symm ▸ yr⟩

include Z in
theorem prikry_pure_vote_neg_impossible {w F X U P L b τ t C i a V q : M.Domain}
    (ult : Maximal_d (ℳ:=M) X U) (O : Cond_order_d M P L P)
    (pc : ∀ p,M.mem p P ↔ MathiasCondition Z w F X U p)
    (order : ∀p q,Rd_entry_d p q L↔M.mem p P∧M.mem q P∧MathiasOrder p q)
    (vt : MathiasTree Z w F X U t V) (qv : KPair_d M q t V)
    (check : Check_d M b i a)
    (neg : PrikryNegMem (M:=M) P L q a τ)
    (vote : PrikryPureVote Z w F X U P L b τ t C i) : False := by
  obtain ⟨W,wt,wc,r,a',rw,check',pos⟩ := vote
  obtain rfl := check_unique_l M Z.1 (check_ind_l M Z) b i a a' check check'
  obtain ⟨H,ht,hw,hv⟩ := mathias_intersection Z ult wt vt (fun _ h=>h) wt.2.1
  obtain ⟨s,sh⟩ := J.total t H
  have sp := (pc s).mpr ⟨t,H,sh,ht⟩
  have rp := (pc r).mpr ⟨t,W,rw,wt⟩
  have qp := (pc q).mpr ⟨t,V,qv,vt⟩
  have sr := (order s r).mpr ⟨sp,rp,t,H,t,W,sh,rw,fun _ h=>h,hw⟩
  have sq := (order s q).mpr ⟨sp,qp,t,H,t,V,sh,qv,fun _ h=>h,hv⟩
  exact neg s sp sq ((regular_mem_l O a τ).1 r s rp
    ⟨sp,fun eq=>KP.mem_irrefl_d K P (eq ▸ sp),sr⟩ pos)

#print axioms prikry_pure_vote_od
#print axioms prikry_pure_vote_neg_impossible
end UltimateL.RouteCol
