import UBDerivedBoundedProbeHit
import ColumnZhuPrefixRankPreservation
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro.WeakCollapse
open UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (CM:M.Models ZFC)
local_alias "Z"=>ZFC.models_zf_l CM
local_alias "I"=>kp_pair_l (ZF.modelsKP Z)
set_option maxHeartbeats 4500000

variable {w lam P R:M.Domain}{G:M.Domain→Prop}
variable {e:FullMap M (extension_l M Z P R P G)}

/-- Every genuine old inaccessible above the bounded standard
collapse remains an actual inaccessible in its true stage model. -/
theorem zhu_standard_stage_inacc_preserved
    (s:OrdinaryHCStage (w:=w) (δ:=lam) CM e)
    (hw:M.IsOmega w){κ:M.Domain}(wκ:M.mem w κ)(aκ:M.mem s.α κ)
    (reg:M.IsRegularCardinal I κ)(str:M.IsStrongLimitCardinal I κ):
    let J:=kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))
    s.model.IsRegularCardinal J (s.j.map κ)∧s.model.IsStrongLimitCardinal J (s.j.map κ):=by
  obtain ⟨μ,μκ,small⟩:=vp_probe_small_levy_bound CM hw wκ aκ reg str s.low
  let O:=Levy.poset Z s.low
  obtain ⟨b,bg⟩:=s.gen.inhabited
  obtain ⟨j0,ck,jf,ji⟩:=check_map_l O Z s.gen bg
  have eq:j0=s.j.map:=funext fun a=>(gval_check_map_l O Z s.gen bg j0 ck a (s.j.map a)).mp (s.ground a)
  have r:=small_regular_l O CM s.gen hw wκ μκ small bg j0 ji jf ck reg
  have st:=small_strong_limit_l O CM s.gen hw wκ μκ small bg j0 ji jf ck str
  exact ⟨eq ▸ r,eq ▸ st⟩

/-- The actual shifted model has cofinally many checked uncountable
cardinals above any designated old scale. Its checked λ remains an
infinite cardinal. The selected successor cut is genuinely below
λ, not a formal successor chosen outside the original ordinals. -/
theorem zhu_standard_stage_cofinal_cardinals
    (s:OrdinaryHCStage (w:=w) (δ:=lam) CM e)
    (hw:M.IsOmega w)(inf:M.IsInfiniteCardinal I w lam)
    (cof:∀α,M.mem α lam→∃κ,M.mem κ lam∧M.mem α κ∧M.mem w κ∧
      M.IsRegularCardinal I κ∧M.IsStrongLimitCardinal I κ):
    let N:=s.model
    let J:=kp_pair_l (ZF.modelsKP (ZFC.models_zf_l s.zfc))
    N.IsInfiniteCardinal J (s.j.map w) (s.j.map lam)∧
    ∀ θ,M.mem θ lam→∃κ a,M.mem κ lam∧M.mem a lam∧M.mem θ κ∧M.mem s.α κ∧
      M.SuccessorOf a κ∧N.IsUncountableCardinal J (s.j.map w) (s.j.map κ) ∧
      N.SuccessorOf (s.j.map a) (s.j.map κ)∧N.mem (s.j.map a) (s.j.map lam):=by
  dsimp only
  let N:=s.model
  let NZ:=ZFC.models_zf_l s.zfc
  let J:=kp_pair_l (ZF.modelsKP NZ)
  obtain ⟨κ,κl,aκ,wκ,reg,str⟩:=cof s.α s.lt
  obtain ⟨μ,μκ,small⟩:=vp_probe_small_levy_bound CM hw wκ aκ reg str s.low
  let O:=Levy.poset Z s.low
  obtain ⟨b,bg⟩:=s.gen.inhabited
  obtain ⟨j0,ck,jf,ji⟩:=check_map_l O Z s.gen bg
  have eq:j0=s.j.map:=funext fun a=>(gval_check_map_l O Z s.gen bg j0 ck a (s.j.map a)).mp (s.ground a)
  have wl:=inf.1.1.transitive κ κl w wκ
  have μl:=inf.1.1.transitive κ κl μ μκ
  have card:=small_cardinal_l O CM s.gen hw wl μl small bg j0 ji jf ck inf.1
  have newInf:N.IsInfiniteCardinal J (s.j.map w) (s.j.map lam):=⟨eq ▸ card,
    ZF.exists_inclusionInjection NZ J
      ((image_ordinal_l s.j.map s.j.inj s.j.full Z.1 (fun _=>KP.mem_minimal_exists_d (ZF.modelsKP NZ)) inf.1.1).transitive.memberSubset (s.j.mem.mpr wl))⟩
  refine ⟨newInf,?_⟩
  intro θ θl
  obtain ⟨κ1,κ1l,θκ,wκ1,reg1,str1⟩:=cof θ θl
  obtain ⟨κ2,κ2l,κ12,wκ2,reg2,str2⟩:=cof κ1 κ1l
  obtain ⟨κ3,κ3l,aκ3,wκ3,reg3,str3⟩:=cof s.α s.lt
  have choose:∃δ,M.mem δ lam∧M.mem θ δ∧M.mem s.α δ∧M.mem w δ∧M.IsRegularCardinal I δ∧M.IsStrongLimitCardinal I δ:=by
    rcases (reg2.isCardinal.1.trichotomy Z.1 reg3.isCardinal.1
        (KP.difference_exists_d (ZF.modelsKP Z)) (KP.intersection_exists_d (ZF.modelsKP Z) κ2 κ3)) with eq|h|h
    · have same:=Z.1.eq_of_same_members κ2 κ3 eq
      exact ⟨κ2,κ2l,reg2.isCardinal.1.transitive κ1 κ12 θ θκ,same.symm ▸ aκ3,wκ2,reg2,str2⟩
    · exact ⟨κ3,κ3l,reg3.isCardinal.1.transitive κ2 h θ (reg2.isCardinal.1.transitive κ1 κ12 θ θκ),
        aκ3,wκ3,reg3,str3⟩
    · exact ⟨κ2,κ2l,reg2.isCardinal.1.transitive κ1 κ12 θ θκ,reg2.isCardinal.1.transitive κ3 h s.α aκ3,wκ2,reg2,str2⟩
  obtain ⟨δ,δl,θδ,aδ,wδ,regδ,strδ⟩:=choose
  obtain ⟨regD,_⟩:=zhu_standard_stage_inacc_preserved CM s hw wδ aδ regδ strδ
  obtain ⟨a,succ⟩:=KP.exists_successor (ZF.modelsKP Z) δ
  obtain ⟨δ',δ'l,δδ',_,reg',_⟩:=cof δ δl
  obtain ⟨b',b'δ',δb⟩:=reg'.isLimitOrdinal.2.2 δ δδ'
  have oa:=KP.successor_isOrdinal (ZF.modelsKP Z) regδ.isCardinal.1 succ
  have ob:=reg'.isCardinal.1.mem b'δ'
  have al:M.mem a lam:=by
    rcases oa.trichotomy Z.1 ob (KP.difference_exists_d (ZF.modelsKP Z))
      (KP.intersection_exists_d (ZF.modelsKP Z) a b') with he|lt|gt
    · exact (Z.1.eq_of_same_members a b' he).symm ▸ inf.1.1.transitive δ' δ'l b' b'δ'
    · exact inf.1.1.transitive δ' δ'l a (reg'.isCardinal.1.transitive b' b'δ' a lt)
    · rcases (succ b').mp gt with h|h
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (regδ.isCardinal.1.transitive b' h δ δb)).elim
      · have hb:=Z.1.eq_of_same_members b' δ h
        exact (KP.mem_irrefl_d (ZF.modelsKP Z) δ (hb ▸ δb)).elim
  exact ⟨δ,a,δl,al,θδ,aδ,succ,⟨regD.isCardinal,s.j.mem.mpr wδ⟩,
    image_successor_l (hEN:=NZ.1) s.j.map s.j.inj s.j.full Z.1 succ,s.j.mem.mpr al⟩

#print axioms zhu_standard_stage_inacc_preserved
#print axioms zhu_standard_stage_cofinal_cardinals
end UltimateL.RouteCol
