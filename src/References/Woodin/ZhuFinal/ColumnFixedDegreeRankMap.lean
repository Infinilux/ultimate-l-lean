import ColumnFixedLosNative3
import ColumnFixedLosNative4
import UBMaximalCodeStable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

theorem fixed_degree_rank_map {R S D U γ Y I δ k : M.Domain}
    (deg : RelDegreeSpace R S D) (martin : RelMartin R S D U) (ultra : Maximal_d (ℳ:=M) D U)
    (tab : VpRankTable Z R S γ Y I δ k) :
    ∃ F Q,M.IsFunctionSpace J F D γ ∧ M.IsSetFunctionFromTo J Q F δ ∧ M.IsSetSurjectiveOnto J Q F δ ∧
      (∀ f g a,M.mem f I → M.mem g F → VpDegreeFactor (M:=M) R S D f g → Rd_entry_d f a k → Rd_entry_d g a Q) ∧
      ∀ f g a b,Rd_entry_d f a Q → Rd_entry_d g b Q →
        (a=b ↔ ∃p,M.mem p U∧GroundEqOn f g p) ∧
        (M.mem a b ↔ ∃p,M.mem p U∧GroundMemOn f g p) := by
  obtain ⟨F,space⟩ := ZF.exists_functionSpace Z J D γ
  have cmp {f f' g g' a b} (fi : M.mem f I) (fi' : M.mem f' I)
      (gf : M.mem g F) (gf' : M.mem g' F)
      (fac : VpDegreeFactor (M:=M) R S D f g) (fac' : VpDegreeFactor (M:=M) R S D f' g')
      (fa : Rd_entry_d f a k) (f'b : Rd_entry_d f' b k) :
      (a=b ↔ ∃p,M.mem p U∧GroundEqOn g g' p) ∧
      (M.mem a b ↔ ∃p,M.mem p U∧GroundMemOn g g' p) := by
    have _ := fi; have _ := fi'
    have comp := vp_factor_compare Z deg martin fac fac' ((space g).mp gf) ((space g').mp gf')
    have read := tab.read f f' a b fa f'b
    refine ⟨(read.1.trans comp.1.symm).trans ?_, (read.2.trans comp.2.symm).trans ?_⟩
    · exact exists_congr fun p=>and_congr_right fun _=>forall_congr' fun x=>imp_congr_right fun _=>⟨
        fun ⟨y,yγ,xy,xy'⟩=>⟨y,xy,xy'⟩,fun ⟨y,xy,xy'⟩=>⟨y,((space g).mp gf).output_mem_of_pairMember xy,xy,xy'⟩⟩
    · exact exists_congr fun p=>and_congr_right fun _=>forall_congr' fun x=>imp_congr_right fun _=>⟨
        fun ⟨y,yγ,z,zγ,xy,xz,yz⟩=>⟨y,z,xy,xz,yz⟩,fun ⟨y,z,xy,xz,yz⟩=>⟨y,
          ((space g).mp gf).output_mem_of_pairMember xy,z,((space g').mp gf').output_mem_of_pairMember xz,xy,xz,yz⟩⟩
  obtainₛ (point) Q,qf,qr := ⟪g∈F ↦ a∈δ | ∃ f∈I,VpDegreeFactor(R,S,D,f,g) ∧ rd_entry0_sat_l(f,a,k)⟫ using J
  case value =>
    intro g gf
    obtain ⟨f,ff,fi,fac⟩ := vp_factor_lift Z deg ((space g).mp gf)
    have fm := (tab.inv f).mpr ⟨(tab.space f).mpr ff,fi⟩
    obtain ⟨a,aδ,fa⟩ := tab.fn.2.2 f fm
    refine ⟨a,aδ,⟨f,fm,fac,fa⟩,?_⟩
    rintro b ⟨f',fi',fac',f'b⟩
    exact (cmp fm fi' gf gf fac fac' fa f'b).1.mpr ⟨D,ultra.1.2.1,fun x xd=>by
      obtain ⟨y,yg,xy⟩ := ((space g).mp gf).2.2 x xd
      exact ⟨y,xy,xy⟩⟩
  refine ⟨F,Q,space,qf,?_,?_,?_⟩
  · intro a aδ
    obtain ⟨f,fi,fa⟩ := tab.onto a aδ
    obtain ⟨g,gf,fac⟩ := vp_invariant_factor Z deg ((tab.space f).mp ((tab.inv f).mp fi).1) ((tab.inv f).mp fi).2
    exact ⟨g,(space g).mpr gf,(qr g a).mpr ⟨(space g).mpr gf,f,fi,fac,fa⟩⟩
  · intro f g a fi gf fac fa
    exact (qr g a).mpr ⟨gf,f,fi,fac,fa⟩
  · intro f g a b fa gb
    obtain ⟨ff,h,hi,hfac,ha⟩ := (qr f a).mp fa
    obtain ⟨gg,j,ji,jfac,jb⟩ := (qr g b).mp gb
    exact cmp hi ji ff gg hfac jfac ha jb

#print axioms fixed_degree_rank_map
end UltimateL.RouteCol
