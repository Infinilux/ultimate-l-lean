import UBDerivedWoodinStem
import UBDerivedPrikryCapture
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2400000
include Z in
/-- One actual table for the joint Prikry master. Its row is the
larger of the two actual old countable ordinal bounds (no new
countable choice or external ordinals). -/
theorem vp_joint_stem_clock {w F B L C V : M.Domain}
    (bf : M.IsSetFunctionFromTo J B F L) (cf : M.IsSetFunctionFromTo J C F V)
    (bo : ∀ s a,Rd_entry_d s a B→M.IsOrdinal a∧
      ∃ f,M.IsSetFunctionFromTo J f w a∧M.IsSetSurjectiveOnto J f w a)
    (co : ∀ s a,Rd_entry_d s a C→M.IsOrdinal a∧
      ∃ f,M.IsSetFunctionFromTo J f w a∧M.IsSetSurjectiveOnto J f w a) :
    ∃ H W,M.IsSetFunctionFromTo J H F W∧
      (∀s a,Rd_entry_d s a H→M.IsOrdinal a∧
        ∃ f,M.IsSetFunctionFromTo J f w a∧M.IsSetSurjectiveOnto J f w a)∧
      (∀s a b,Rd_entry_d s a B→Rd_entry_d s b H→M.MemberSubset a b)∧
      (∀s a b,Rd_entry_d s a C→Rd_entry_d s b H→M.MemberSubset a b) := by
  obtain ⟨T,tp⟩ := KP.exists_pair K L V
  obtain ⟨W,wu⟩ := KP.exists_union K T
  have join a (ha : M.mem a L) : M.mem a W := (wu a).mpr ⟨L,(tp L).mpr (.inl rfl),ha⟩
  have join' a (ha : M.mem a V) : M.mem a W := (wu a).mpr ⟨V,(tp V).mpr (.inr rfl),ha⟩
  obtainₛ (point) H,hf,hr:=⟪s∈F ↦ a∈W | ∃b c,rd_entry0_sat_l(s,b,B)∧rd_entry0_sat_l(s,c,C)∧
    b⊆a∧c⊆a∧(a=b∨a=c)⟫ using J
  case value =>
    intro s sf
    obtain ⟨b,bL,sb⟩ := bf.2.2 s sf
    obtain ⟨c,cV,sc⟩ := cf.2.2 s sf
    have uniq {a v : M.Domain} (ab : M.MemberSubset b a) (ac : M.MemberSubset c a)
        (ae : a=b∨a=c) (vb : M.MemberSubset b v) (vc : M.MemberSubset c v)
        (ve : v=b∨v=c) : a=v :=
      Z.1.eq_of_same_members _ _ fun x=>⟨fun h=>ae.elim (fun eq=>vb x (eq ▸ h)) (fun eq=>vc x (eq ▸ h)),
        fun h=>ve.elim (fun eq=>ab x (eq ▸ h)) (fun eq=>ac x (eq ▸ h))⟩
    have mk {a} (aw : M.mem a W) (ba : M.MemberSubset b a) (ca : M.MemberSubset c a) (ae:a=b∨a=c) :
        ∃ u,M.mem u W∧(∃ b c,Rd_entry_d s b B∧Rd_entry_d s c C∧M.MemberSubset b u∧M.MemberSubset c u∧(u=b∨u=c))∧
          ∀ v,(∃ b c,Rd_entry_d s b B∧Rd_entry_d s c C∧M.MemberSubset b v∧M.MemberSubset c v∧(v=b∨v=c))→u=v := by
      refine ⟨a,aw,⟨b,c,sb,sc,ba,ca,ae⟩,?_⟩
      rintro v ⟨b',c',sb',sc',vb,vc,ve⟩
      have eb := bf.1.2 s b b' sb sb'
      have ec := cf.1.2 s c c' sc sc'
      subst b'
      subst c'
      exact uniq ba ca ae vb vc ve
    rcases KP.ordinal_trichotomy_l K (bo s b sb).1 (co s c sc).1 with eq|lt|gt
    · exact mk (join b bL) (fun _ h=>h) (eq ▸ fun _ h=>h) (.inl rfl)
    · exact mk (join' c cV) ((co s c sc).1.transitive.memberSubset lt) (fun _ h=>h) (.inr rfl)
    · exact mk (join b bL) (fun _ h=>h) ((bo s b sb).1.transitive.memberSubset gt) (.inl rfl)
  refine ⟨H,W,hf,?_,?_,?_⟩
  · intro s a sa
    obtain ⟨_,b,c,sb,sc,_,_,eq⟩ := (hr s a).mp sa
    exact eq.elim (fun e=>e.symm ▸ bo s b sb) (fun e=>e.symm ▸ co s c sc)
  · intro s a b sa sb
    obtain ⟨_,a',c,sa',_,sub,_,_⟩ := (hr s b).mp sb
    exact (bf.1.2 s a a' sa sa').symm ▸ sub
  · intro s a b sa sb
    obtain ⟨_,c,a',_,sa',_,sub,_⟩ := (hr s b).mp sb
    exact (cf.1.2 s a a' sa sa').symm ▸ sub

#print axioms vp_joint_stem_clock
end UltimateL.HODSeat.RelativeDegree.Vopenka
