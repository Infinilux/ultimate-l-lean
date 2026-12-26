import ColumnZhuNestedCertPacket
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker
open UltimateL.HODSeat.UBScaleSource UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
set_option maxHeartbeats 1800000

include Z in
theorem zhu_augmented_cert_source {w R z S Λ P Q C F T NP one:M.Domain}
    (real:Baire_d I w R) (so:∀a,M.mem a S→M.IsOrdinal a)
    (max:∀P,(∀a,M.mem a P→M.IsOrdinal a)→∃c,M.mem c R∧∀x,M.mem x R→
      RelLe (M:=M) z c x→RelativeIncl (M:=M) R P S x)
    (ol:M.IsOrdinal Λ) (pp:M.IsCartesianProduct I P w Λ)(qp:M.IsCartesianProduct I Q w P)(cp:M.IsCartesianProduct I C w Q)
    (fs:Fseq_space_d I w C F)(tree:Tree_d F T)
    (np:Npair_d I w NP)(ow:M.mem one w):
    ∃S' c K',(∀a,M.mem a S'→M.IsOrdinal a)∧M.mem c R∧VpPairPacket Z S' S K'∧
      (∀x V,Seed (M:=M) S' x V→La_d V S∧La_d V w∧La_d V Λ∧La_d V P∧La_d V Q∧
        La_d V C∧La_d V F∧La_d V T∧La_d V NP∧La_d V one)∧
      (∀x,M.mem x R→RelLe (M:=M) z c x→∀y,M.mem y R→(RelLe S' y x↔RelLe S y x))∧
      ∀P,(∀a,M.mem a P→M.IsOrdinal a)→∃d,M.mem d R∧∀x,M.mem x R→
        RelLe (M:=M) z d x→RelativeIncl (M:=M) R P S' x:=by
  obtain ⟨K',ko,read⟩:=zhu_nested_cert_packet Z real.1 ol pp qp cp fs tree np ow
  obtain ⟨S',c,s'o,pack,cr,lc,cone⟩:=zhu_maximal_augment Z real so ko max
  refine ⟨S',c,K',s'o,cr,pack,?_,cone,?_⟩
  · intro x V sv
    obtain ⟨U,su⟩:=seed_exists Z K' x
    obtain ⟨s,k⟩:=lc x V sv
    obtain ⟨wU,lU,pU,qU,cU,fU,tU,nU,oU⟩:=read x U su
    have mono {y:M.Domain}(h:La_d U y):La_d V y:=seed_mono_both Z su k (sv.contains_right Z) sv.transitive h
    exact ⟨s,mono wU,mono lU,mono pU,mono qU,mono cU,mono fU,mono tU,mono nU,mono oU⟩
  · intro A ao
    obtain ⟨d,dr,ad⟩:=max A ao
    refine ⟨d,dr,fun x xr dx y yr ay=>?_⟩
    have sy:=ad x xr dx y yr ay
    obtain ⟨U,su⟩:=seed_exists Z S x
    obtain ⟨V,sv⟩:=seed_exists Z S' x
    exact (rel_le_seed Z sv).mpr (seed_mono_both Z su (lc x V sv).1
      (sv.contains_right Z) sv.transitive ((rel_le_seed Z su).mp sy))

#print axioms zhu_augmented_cert_source
end UltimateL.RouteCol
