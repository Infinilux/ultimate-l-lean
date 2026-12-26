import RouteATransferTape
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.RouteAOriginal.RankMarker UltimateL.RouteAOriginal.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure RootMenu (Cs w Ops R : M.Domain) : Prop where
  rud : RudMenu Cs w Ops R
  tapes : TapeMenu Cs w Ops R
  localRead : FixedMenu Cs w Ops R
  rank : Served Cs w Ops R rankQuery rankClosed
  func : Served Cs w Ops R fnQuery fnClosed

private def triple {V : Type} (a b c : V) : Fin 3 → V := fun j=>[a,b,c].get j
private theorem mappedTriple {P a b c a' b' c' : M.Domain}
    (aa : Rd_entry_d a a' P) (bb : Rd_entry_d b b' P) (cc : Rd_entry_d c c' P) :
    ∀j,Rd_entry_d (triple a b c j) (triple a' b' c' j) P :=
  Fin.cases aa (Fin.cases bb (Fin.cases cc (fun j=>j.elim0)))

/-- Strong order of quantifiers: the finite list is chosen from the prior real
root BEFORE the moving hull and its collapse. If the finite list is named and
the original x,ω are fixed, then the SAME x is decoded by the ORIGINAL formula,
with no restrictions on possible competing roots. No KP on U,T and no prior
target Root, rank, truth, decoder, nor any form of full elementarity. -/
theorem actual_fixed_root {S β U w x : M.Domain}
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (lev : Ja_d S β U)
    (ow : M.IsOmega w) (wu : M.mem w U) (root : GhNativeRootDecoder U x decode) :
    ∃ L : List M.Domain,(∀ a∈L,M.mem a U) ∧
      ∀ {H T P Cs Ops R h0},(sys : System Z U H T P Cs w Ops R h0) →
        RootMenu Cs w Ops R → (∀ a∈L,M.mem a H) →
        Rd_entry_d w w P → Rd_entry_d x x P → GhNativeRootDecoder T x decode := by
  have ut := ja_transitive_l S (ZF.models_kpi_l Z) trS lev.2
  have ur := plain_jensen_limit_rud Z lim lev
  obtain ⟨q,hit⟩ := (gh_fixed_hit_exists Z ut ur ow wu).mp root
  obtain ⟨A,z,p,t,X,e,a,s,_,xu,Xu,eu,au,su,pair,pair',rk,empt,ein,syn,seq,lo⟩ :=
    (gh_root_tape_read Z ut ur ow wu).mp hit
  obtain ⟨B,F,bu,fu,valid⟩ := rk
  obtain ⟨E,assign,pos,neg⟩ := lo
  let L := [q,A,z,p,t,X,e,a,s,B,F,E]
  have all : ∀v∈L,M.mem v U := by
    dsimp only [L];simp only [List.forall_mem_cons]
    exact ⟨pair'.2.2.1,pair.1,pair.2.1,pair'.2.1,pair'.1,Xu,eu,au,su,bu,fu,assign.1,by simp⟩
  refine ⟨L,all,?_⟩
  intro H T P Cs Ops R h0 sys stock names ww xx
  let image (v : M.Domain) (vh : M.mem v H) := Classical.choose (sys.iso.function.2.1 v vh)
  have point (v : M.Domain) (vh : M.mem v H) : Rd_entry_d v (image v vh) P :=
    (Classical.choose_spec (sys.iso.function.2.1 v vh)).2
  have qp := point q (names q (by simp [L]))
  have Ap := point A (names A (by simp [L]))
  have zp := point z (names z (by simp [L]))
  have pp := point p (names p (by simp [L]))
  have tp := point t (names t (by simp [L]))
  have Xp := point X (names X (by simp [L]))
  have ep := point e (names e (by simp [L]))
  have ap := point a (names a (by simp [L]))
  have sp := point s (names s (by simp [L]))
  have Bp := point B (names B (by simp [L]))
  have Fp := point F (names F (by simp [L]))
  have Ep := point E (names E (by simp [L]))
  have wt := (sys.iso.function.bound_l ww).2
  have tt := target_rud Z sys stock.rud
  have t1 := tape_transfer Z sys lev stock.rud stock.tapes .pair _ _ (mappedTriple Ap zp tp)
    (gh_carry_pair Z lim lev pair)
  have t2 := tape_transfer Z sys lev stock.rud stock.tapes .pair _ _ (mappedTriple tp pp qp)
    (gh_carry_pair Z lim lev pair')
  have t3 := tape_transfer Z sys lev stock.rud stock.tapes .syn _ _ (mappedTriple ww ap zp)
    (gh_carry_syntax Z lim lev ow syn)
  have t4 := tape_transfer Z sys lev stock.rud stock.tapes .seq _ _ (mappedTriple ww sp pp)
    (gh_carry_sequence Z lim lev ow seq)
  let ps : Fin 7 → M.Domain := fun i=>[w,X,e,a,s,x,E].get i
  let qs : Fin 7 → M.Domain := fun i=>[w,image X (names _ (by simp [L])),image e (names _ (by simp [L])),
    image a (names _ (by simp [L])),image s (names _ (by simp [L])),x,image E (names _ (by simp [L]))].get i
  have mp : ∀j,Rd_entry_d (ps j) (qs j) P := Fin.cases ww (Fin.cases Xp (Fin.cases ep (Fin.cases ap
    (Fin.cases sp (Fin.cases xx (Fin.cases Ep (fun i=>i.elim0)))))))
  have l := fixed_local_tape Z sys ut stock.rud stock.localRead stock.func ps qs mp assign pos neg
  apply (gh_fixed_hit_exists Z sys.tt tt ow wt).mpr
  refine ⟨_,(gh_root_tape_read Z sys.tt tt ow wt).mpr
    ⟨_,_,_,_,_,_,_,_,wt,(sys.iso.function.bound_l xx).2,(sys.iso.function.bound_l Xp).2,
     (sys.iso.function.bound_l ep).2,(sys.iso.function.bound_l ap).2,(sys.iso.function.bound_l sp).2,
     t1,t2,rank_under_collapse Z sys stock.rank Ap Xp Bp Fp valid,?_,
     (sys.iso.member _ _ _ _ ep Xp).mp ein,t3,t4,l⟩⟩
  intro u ue
  obtain ⟨v,vu⟩ := sys.iso.onto u (sys.tt _ (sys.iso.function.bound_l ep).2 u ue)
  exact empt v ((sys.iso.member _ _ _ _ vu ep).mpr ue)

#print axioms actual_fixed_root
end UltimateL.RouteA
