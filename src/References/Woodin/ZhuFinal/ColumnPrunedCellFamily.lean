import ColumnPrunedNoSmall
import ColumnFixedOD

namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka UltimateL.HODSeat.UBScaleSource
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

noncomputable def prunedCellPay_m {n:Nat} (P x:Term n):Formula 1 n :=
  (vpPay_m prunedCellFormula).bind (Fin.cases P (fun _=>x))
@[simp] theorem prunedCellPay_m_freeClosed {n:Nat} (P x:Term n)
    (p:P.freeSupport=[]) (q:x.freeSupport=[]):(prunedCellPay_m P x).FreeClosed:=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ (Fin.cases p (fun _=>q)) _).mpr
    (vpPay_closed prunedCellFormula pruned_cell_formula_closed)

theorem prunedCellPay_sat_l {n:Nat} (ρ:Env M n) (P x:Term n):
    Formula.satisfies ρ (prunedCellPay_m P x)↔PrunedCellPay (P.eval ρ) (x.eval ρ):=by
  rw [prunedCellPay_m,Formula.satisfies_bind]
  exact Formula.closed_env_l _ (vpPay_closed prunedCellFormula pruned_cell_formula_closed)
    (funext (Fin.cases rfl (Fin.cases rfl (fun i=>i.elim0))))

set_predicate PrunedCellCandidate / prunedCellCandidate_m (p cap R U G E C L a i S) in M using Z, Z.1, J :=
  ⟪(∃ μ∈cap,S⊆μ)∧ ob_sat_l(p,S) ∧
    (∀x∈R,prunedCellPay_sat_l(S,x)↔∃q,ChildIndex(U,G,a,q,i)∧GhFirstBooleanChild(U,E,C,L,a,q,x))∧
    ∃x∈R,prunedCellPay_sat_l(S,x)⟫

set_predicate PrunedGateGood / prunedGateGood_m (p cap R U G E C L lam a) in M using Z, Z.1, J :=
  ⟪a∈U∧∀i∈lam,∃S,PrunedCellCandidate(p,cap,R,U,G,E,C,L,a,i,S)⟫

include Z in
theorem pruned_cell_first_unique {κ U E C L a x b c:M.Domain}
    (oκ:M.IsOrdinal κ) (uκ:M.MemberSubset U κ) (wf:Wf_rel_d U E)
    (one:GhFirstBooleanChild Z U E C L a b x) (two:GhFirstBooleanChild Z U E C L a c x):b=c:=by
  obtain ⟨G,_,_,_,un⟩:=gh_infinitary_boolean_prune Z oκ uκ wf (R:=U) (N:=C) (F:=L)
  exact un _ _ _ _ one two

/-- A single true OD choice relation, using the same ordinal-diagram
parameter, collects all small cells across all requested clocks. The
gate is chosen once, before selecting individual cell packets. -/
theorem pruned_cell_family {p cap R κ U G E C L I0:M.Domain}
    (oκ:M.IsOrdinal κ) (uκ:M.MemberSubset U κ) (wf:Wf_rel_d U E)
    (capOrd:M.IsOrdinal cap) (support:∀lam,M.mem lam I0→M.MemberSubset lam cap)
    (existsGate:∀lam,M.mem lam I0→∃a,PrunedGateGood Z p cap R U G E C L lam a):
    ∃X A F Q,M.IsSetFunctionFromTo J A I0 U∧M.IsSetFunctionFromTo J F X Q∧
      (∀t,M.mem t X↔∃lam,M.mem lam I0∧∃i,M.mem i lam∧KPair_d M t lam i)∧
      (∀t S,Rd_entry_d t S F→∃μ,M.mem μ cap∧M.MemberSubset S μ)∧
      (∀t S,Rd_entry_d t S F→∃x,M.mem x R∧PrunedCellPay S x)∧
      ∀lam i j t u S T x,
        KPair_d M t lam i→KPair_d M u lam j→Rd_entry_d t S F→Rd_entry_d u T F→
        M.mem x R→PrunedCellPay S x→PrunedCellPay T x→i=j :=by
  obtainₛ (point) A,af,ar:=⟪lam∈I0 ↦ a∈U |
    PrunedGateGood(p,cap,R,U,G,E,C,L,lam,a)∧
      ∀b∈a,¬PrunedGateGood(p,cap,R,U,G,E,C,L,lam,b)⟫ using J
  case value =>
    intro lam hlam
    obtainₛ V,vr:=⟪a∈U | PrunedGateGood(p,cap,R,U,G,E,C,L,lam,a)⟫
    obtain ⟨b,bg⟩:=existsGate lam hlam
    obtain ⟨a,av,min⟩:=KP.mem_minimal_exists_d K ⟨b,(vr b).mpr ⟨bg.1,bg⟩⟩
    obtain ⟨au,good⟩:=(vr a).mp av
    have amin b (ba:M.mem b a) (bg:PrunedGateGood Z p cap R U G E C L lam b):False:=
      min b ((vr b).mpr ⟨bg.1,bg⟩) ba
    refine ⟨a,au,⟨good,amin⟩,?_⟩
    rintro b ⟨bg,bmin⟩
    rcases oκ.compare_eq_l Z.1 (uκ a au) (uκ b bg.1) with eq|ab|ba
    · exact eq
    · exact (bmin a ab good).elim
    · exact (amin b ba bg).elim
  obtainₛ Y,yp:=⟪I0×cap⟫ using J
  obtainₛ X,xr:=⟪t∈Y | ∃lam∈I0,∃i∈lam,kpair0_sat_l(t,lam,i)⟫
  have xd t:M.mem t X↔∃lam,M.mem lam I0∧∃i,M.mem i lam∧KPair_d M t lam i:=by
    refine (xr t).trans ⟨And.right,?_⟩
    rintro ⟨lam,hl,i,hi,ti⟩
    exact ⟨(yp t).mpr ⟨lam,hl,i,support lam hl i hi,ti⟩,lam,hl,i,hi,ti⟩
  obtainₛ Q,pow:=⟪𝒫(cap)⟫
  obtainₛ W,wr:=⟪X∪Q⟫
  obtainₛ P,_rel,pr:=⟪t,S∈W | t∈X∧S∈Q∧∃lam∈I0,∃i∈lam,∃a∈U,
    kpair0_sat_l(t,lam,i)∧rd_entry0_sat_l(lam,a,A)∧PrunedCellCandidate(p,cap,R,U,G,E,C,L,a,i,S)⟫ using J
  obtain ⟨F,ff,fr⟩:=fixed_od_uniformize Z (p:=p) (P:=P) (D:=X) (Y:=Q) (by
    intro t tx
    obtain ⟨lam,hl,i,hi,ti⟩:=(xd t).mp tx
    obtain ⟨a,au,la⟩:=af.2.2 lam hl
    obtain ⟨S,sg⟩:=((ar lam a).mp la).2.1.2 i hi
    obtain ⟨μ,mc,sm⟩:=sg.1
    have sq: M.mem S Q:=(pow S).mpr (fun b bs=>
      capOrd.transitive μ mc b (sm b bs))
    exact ⟨S,sq,(pr t S).mpr ⟨(wr t).mpr (.inl tx),(wr S).mpr (.inr sq),tx,sq,lam,hl,i,hi,a,au,ti,la,sg⟩,sg.2.1⟩)
  refine ⟨X,A,F,Q,af,ff,xd,?_,?_,?_⟩
  · intro t S ts
    obtain ⟨_,_,_,_,lam,hl,i,hi,a,au,ti,la,sg⟩:=(pr t S).mp (fr t S ts)
    exact sg.1
  · intro t S ts
    obtain ⟨_,_,_,_,lam,hl,i,hi,a,au,ti,la,sg⟩:=(pr t S).mp (fr t S ts)
    exact sg.2.2.2
  · intro lam i j t u S T x ti uj ts ut hx sx tx
    obtain ⟨_,_,_,_,lam',hl,i',hi,a,au,ti',la,sg⟩:=(pr t S).mp (fr t S ts)
    obtain ⟨_,_,_,_,lam'',hl',j',hj,b,bu,uj',lb,tg⟩:=(pr u T).mp (fr u T ut)
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M ti ti'
    obtain ⟨rfl,rfl⟩:=kpair_injective_l M uj uj'
    obtain rfl:=af.1.2 _ _ _ la lb
    obtain ⟨q,qi,qx⟩:=(sg.2.2.1 x hx).mp sx
    obtain ⟨r,rj,rx⟩:=(tg.2.2.1 x hx).mp tx
    exact (child_index_laws Z oκ uκ qi rj).1.mp (pruned_cell_first_unique Z oκ uκ wf qx rx)
#print axioms pruned_cell_family
end UltimateL.RouteCol
