import UBPointedGenericTransfer
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 2000000

/-- Select one common finite prefix from ANY true set of allowed
prefixes covering a positive condition. -/
theorem vp_positive_prefix {w R S F A p idx : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (num : Gs_number_d J w F idx) (as : M.MemberSubset A F)
    (sub : M.MemberSubset p R) (positive : RelPositive R S p)
    (cover : ∀ x,M.mem x p → ∃ s,M.mem s A ∧ M.MemberSubset s x) :
    ∃ s,M.mem s A ∧ ∃ q,M.MemberSubset q p ∧ RelPositive R S q ∧
      ∀ x,M.mem x q → M.MemberSubset s x := by
  obtainₛ V,uv := ⟪R ∪ w⟫
  obtainₛ D,_dr,dr := ⟪x,i ∈ V | ∃ s ∈ A,s ⊆ x ∧ rd_entry0_sat_l(s,i,idx)⟫ using J
  obtain ⟨i,iw,q,qp,qpos,qhit⟩ := vp_positive_countable_cover Z real ad dc sub positive
    (F:=D) (fun x xp=>by
      obtain ⟨s,sa,sx⟩ := cover x xp
      obtain ⟨i,iw,si⟩ := num.function.1.2.2 s (as s sa)
      exact ⟨i,iw,(dr x i).mpr ⟨(uv x).mpr (.inl (sub x xp)),(uv i).mpr (.inr iw),s,sa,sx,si⟩⟩)
  obtain ⟨z,_,zw⟩ := real.1.1.1
  obtain ⟨c,cf,_⟩ := fn0_constant_l K (A:=w) zw
  obtain ⟨y,yr,yq,_⟩ := qpos c ((real.2 c).mpr (fn0_function_l K cf))
  obtain ⟨_,_,s,sa,sy,si⟩ := (dr y i).mp (qhit y yq)
  exact ⟨s,sa,q,qp,qpos,fun x xq=>by
    obtain ⟨_,_,t,ta,tx,ti⟩ := (dr x i).mp (qhit x xq)
    exact (num.function.2 s t i si ti).symm ▸ tx⟩

theorem vp_generic_prefix {w R S F P L idx A p : M.Domain} {G : M.Domain → Prop}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (num : Gs_number_d J w F idx) (as : M.MemberSubset A F)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P G) (pg : G p)
    (cover : ∀ x,M.mem x p → ∃ s,M.mem s A ∧ M.MemberSubset s x) :
    ∃ s,M.mem s A ∧ ∃ q,G q ∧ ∀ x,M.mem x q → M.MemberSubset s x := by
  obtainₛ D,dr := ⟪q ∈ P | ∃ s ∈ A,∀ x ∈ q,s ⊆ x⟫
  have dense : Dense_d M P L P (fun p=>M.mem p D) p := by
    intro q qp
    obtain ⟨s,sa,u,uq,upos,us⟩ := vp_positive_prefix Z real ad dc num as
      ((pc q).mp qp.1).1 ((pc q).mp qp.1).2 (fun x xq=>cover x (((order q p).mp qp.2.2).2.2 x xq))
    have uP := (pc u).mpr ⟨fun x xu=>((pc q).mp qp.1).1 x (uq x xu),upos⟩
    exact ⟨u,⟨uP,fun e=>KP.mem_irrefl_d K P (e ▸ uP),(order u q).mpr ⟨uP,qp.1,uq⟩⟩,
      (dr u).mpr ⟨uP,s,sa,us⟩⟩
  obtain ⟨q,qg,qd⟩ := gen.meets p pg D dense
  obtain ⟨_,s,sa,us⟩ := (dr q).mp qd
  exact ⟨s,sa,q,qg,us⟩

variable {E : Structure.{0}} (ZE : E.Models ZF)
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
local_alias "KE" => ZF.modelsKP ZE

include ZE in
/-- A common finite prefix on a member of the generic is a prefix of
the *actual* generic real, not merely a ground check-name. -/
theorem vp_prefix_of_generic_real (e : FullMap M E) {w n s p : M.Domain} {H r : E.Domain}
    (read : ∀ n v,Rd_entry_d (e.map n) (e.map v) r ↔ M.mem n w ∧
      ∃ p,E.mem (e.map p) H ∧ ∀ x,M.mem x p → Rd_entry_d n v x)
    (hw : M.IsOmega w) (nw : M.mem n w) (sf : M.IsSetFunctionFromTo J s n w)
    (ph : E.mem (e.map p) H)
    (common : ∀ x,M.mem x p → M.MemberSubset s x) :
    E.MemberSubset (e.map s) r := by
  intro u us
  obtain ⟨u0,u0s,eu⟩ := (e.full s u).mp us
  obtain ⟨i,in',v,vw,uv⟩ := (fn0_of_function_l K sf).1 u0 u0s
  obtain ⟨u',u'p,u'r⟩ := (read i v).mpr ⟨(hw.isOrdinal K).transitive n nw i in',p,ph,
    fun x xp=>⟨u0,uv,common x xp u0 u0s⟩⟩
  have eq := kpair_unique_l E ZE.1 u'p (image_kpair_l e.map e.full uv)
  exact eu ▸ eq ▸ u'r

#print axioms vp_generic_prefix
#print axioms vp_prefix_of_generic_real
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
