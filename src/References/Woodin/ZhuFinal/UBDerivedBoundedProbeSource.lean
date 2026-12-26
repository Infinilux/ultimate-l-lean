import UBDerivedStageShrinkGround
import ColumnZhuBoundedProbeUnion
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Stationary
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Sealing.Measure
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M:Structure.{0}} (CZ:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CZ
local_alias "K"=>ZF.modelsKP Z
local_alias "J"=>kp_pair_l K
set_option maxHeartbeats 2000000

include CZ in
theorem vp_fixed_bounded_probe_source (count:∃ d:Nat→M.Domain,Function.Surjective d)
    {w R B Ω Y F T S lam:M.Domain}
    (old:GroundPair Z w R B Ω Y F T S) (inf:M.IsInfiniteCardinal J w lam)
    (cof:∀ α,M.mem α lam→∃ κ,M.mem κ lam∧M.mem α κ∧M.mem w κ∧
      M.IsRegularCardinal J κ∧M.IsStrongLimitCardinal J κ)
    (comp:∀ Q L,M.CardinalLess J Q lam→Cond_order_d M Q L Q→QComplements Q L w Y F T S):
    ∀ α,M.mem α lam→∃ κ,M.mem α κ∧M.mem κ lam∧M.IsUncountableCardinal J w κ∧
      ∃ P Q,Fseq_space_d J w κ P∧Cond_order_d M P Q P∧
        (∀ a b,Entry_d M a b Q↔M.mem a P∧M.mem b P∧M.MemberSubset b a)∧
      ∃ μ B' G T' S',M.mem μ lam∧M.IsOrdinal μ∧GroundPair Z w R B μ B' G T' S'∧
        QComplements P Q w B' G T' S' := by
  have real:=old.1
  intro α αl
  obtain ⟨κ,κl,ακ,wκ,rκ,sκ⟩:=cof α αl
  obtain ⟨μ,μl,κμ,wμ,rμ,sμ⟩:=cof κ κl
  have infκ:M.IsInfiniteCardinal J w κ:=⟨rκ.isCardinal,ZF.exists_inclusionInjection Z J (rκ.isCardinal.1.transitive.memberSubset wκ)⟩
  have infμ:M.IsInfiniteCardinal J w μ:=⟨rμ.isCardinal,ZF.exists_inclusionInjection Z J (rμ.isCardinal.1.transitive.memberSubset wμ)⟩
  obtain ⟨P,space⟩:=ZF.fseq_space_exists_l J Z real.1 κ
  obtain ⟨Q,order,O,_⟩:=subset_order_l M Z P
  obtain ⟨id,idI⟩:=ZF.exists_identityBijection Z J κ
  have pκ:=ZF.fseq_bound_l J Z real.1 infκ ⟨id,idI.1⟩ space
  obtain ⟨p,pi⟩:=pκ
  obtain ⟨k,ki⟩:=ZF.exists_inclusionInjection Z J (rμ.isCardinal.1.transitive.memberSubset κμ)
  obtain ⟨l,li⟩:=ZF.exists_inclusionInjection Z J (inf.1.1.transitive.memberSubset κl)
  have pless:M.CardinalLess J P lam:=by
    refine ⟨ZF.exists_compositionInjection Z J pi li,?_⟩
    intro eq
    obtain ⟨r,ri⟩:=eq.symm Z J
    have inj:=ZF.exists_compositionInjection Z J ri.1 pi
    have eq' := ZF.equinumerous_of_cardinalLessOrEqual Z J inj ⟨l,li⟩
    exact inf.1.2 κ κl (eq'.symm Z J)
  obtain ⟨o,oe,ow⟩:=real.1.1.1
  have op: M.mem o P:=(space o).mpr ⟨o,ow,ds_empty_fun_l J oe⟩
  have top p (hp:M.mem p P):Rd_entry_d p o Q:=(order p o).mpr ⟨hp,op,fun a ao=>(oe a ao).elim⟩
  obtain ⟨D,dp⟩:=ZF.exists_cartesianProduct Z J w w
  have dκ:=ZF.infinite_product_l J Z real.1 infκ infκ.2 infκ.2 dp
  obtain ⟨U,ν,pool,νμ,usz⟩:=vp_bounded_check_pool Z real.1 sμ infκ κμ ⟨p,pi⟩ dκ op
  obtain ⟨u,ui⟩:=usz
  obtain ⟨v,vi⟩:=ZF.exists_inclusionInjection Z J (rμ.isCardinal.1.transitive.memberSubset νμ)
  obtain ⟨B',G,T',S',pair,comp'⟩:=vp_shrink_ground_pair CZ count old infμ (ZF.exists_compositionInjection Z J pi ki)
    O op top dp pool (ZF.exists_compositionInjection Z J ui vi) (comp P Q pless O)
  exact ⟨κ,ακ,κl,⟨rκ.isCardinal,wκ⟩,P,Q,space,O,order,μ,B',G,T',S',μl,rμ.isCardinal.1,pair,comp'⟩

#print axioms vp_fixed_bounded_probe_source
end UltimateL.HODSeat.RelativeDegree.Vopenka
