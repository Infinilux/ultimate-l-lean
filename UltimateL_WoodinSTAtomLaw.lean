import UltimateL_WoodinSTAddressLaw

/-! Each global atom has a direct formula in the five canonical
degree columns. It does not record any locally chosen code, cone
witness, representative or winning strategy. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w F pc bc oc hc D U κ V PL QL BL TL L H X q G : M.Domain}

set_option maxHeartbeats 3400000 in
set_predicate GhSTFact / ghSTFact_m (w F pc bc oc hc V PL QL BL TL d k f g) in M using Z.1 :=
  ⟪∃ A P Q B N a b, rd_entry0_sat_l(d,A,V) ∧ rd_entry0_sat_l(d,P,PL) ∧
    rd_entry0_sat_l(d,Q,QL) ∧ rd_entry0_sat_l(d,B,BL) ∧ rd_entry0_sat_l(d,N,TL) ∧
    rd_entry0_sat_l(d,a,f) ∧ rd_entry0_sat_l(d,b,g) ∧ a ∈ A ∧ b ∈ A ∧
      GhLarsonRawAtom(w,F,pc,bc,oc,hc,P,Q,B,N,k,a,b)⟫

set_option maxHeartbeats 3400000 in
set_predicate GhSTAtomChart / ghSTAtomChart_m (w F pc bc oc hc V PL QL BL TL U X q G) in M using Z.1 :=
  ⟪∀ k ∈ w, ∀ x ∈ X, ∀ y ∈ X, GhSliceGlobalRel(G,k,x,y) ↔
      ∃ f g, rd_entry0_sat_l(f,x,q) ∧ rd_entry0_sat_l(g,y,q) ∧
        ∃ C ∈ U, ∀ d ∈ C, GhSTFact(w,F,pc,bc,oc,hc,V,PL,QL,BL,TL,d,k,f,g)⟫

include Z in
theorem gh_st_atom_chart {VS PS QS BS TS : M.Domain}
    (base : FilterZF.Base_d (ℳ:=M) D U)
    (addr : GhVarOrdinalAddress Z D U κ H X q)
    (vf : Fn0_d D VS V) (pf : Fn0_d D PS PL) (qf : Fn0_d D QS QL)
    (bf : Fn0_d D BS BL) (tf : Fn0_d D TS TL)
    (raw : GhLarsonIndexedReads w F pc bc oc hc V PL QL BL TL L)
    (atom : ∀ k, M.mem k w → ∀ f g a b, Rd_entry_d f a q → Rd_entry_d g b q →
       (GhSliceGlobalRel (M:=M) G k a b ↔ GhVarAtomLarge (M:=M) U L k f g)) :
    GhSTAtomChart (M:=M) w F pc bc oc hc V PL QL BL TL U X q G := by
  intro k kw a ax b bx
  constructor
  · intro h
    obtain ⟨f,_,fa⟩ := addr.onto a ax
    obtain ⟨g,_,gb⟩ := addr.onto b bx
    obtain ⟨C,cu,v⟩ := (atom k kw f g a b fa gb).mp h
    refine ⟨f,g,fa,gb,C,cu,fun d dc => ?_⟩
    have dd := base.bounds C cu d dc
    obtain ⟨A,_,da⟩ := vf.2.1 d dd
    obtain ⟨P,_,dp⟩ := pf.2.1 d dd
    obtain ⟨Q,_,dq⟩ := qf.2.1 d dd
    obtain ⟨B,_,db⟩ := bf.2.1 d dd
    obtain ⟨N,_,dn⟩ := tf.2.1 d dd
    obtain ⟨u,v,du,dv,hit⟩ := v d dc
    exact ⟨A,P,Q,B,N,u,v,da,dp,dq,db,dn,du,dv,(raw d k A P Q B N kw da dp dq db dn u v).mp hit⟩
  rintro ⟨f,g,fa,gb,C,cu,v⟩
  refine (atom k kw f g a b fa gb).mpr ⟨C,cu,fun d dc => ?_⟩
  obtain ⟨A,P,Q,B,N,u,v,da,dp,dq,db,dn,du,dv,hit⟩ := v d dc
  exact ⟨u,v,du,dv,(raw d k A P Q B N kw da dp dq db dn u v).mpr hit⟩

theorem gh_st_atom_agree {G' : M.Domain}
    (h : GhSTAtomChart (M:=M) w F pc bc oc hc V PL QL BL TL U X q G)
    (g : GhSTAtomChart (M:=M) w F pc bc oc hc V PL QL BL TL U X q G') :
    ∀ k, M.mem k w → ∀ x, M.mem x X → ∀ y, M.mem y X →
      (GhSliceGlobalRel (M:=M) G k x y ↔ GhSliceGlobalRel (M:=M) G' k x y) :=
  fun k kw x hx y hy => (h k kw x hx y hy).trans (g k kw x hx y hy).symm

#print axioms gh_st_atom_chart
#print axioms gh_st_atom_agree
end UltimateL.Intro.RankMarker
