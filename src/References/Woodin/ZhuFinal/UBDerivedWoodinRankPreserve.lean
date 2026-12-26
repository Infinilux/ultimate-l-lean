import UBDerivedRankImage
import YesMetaZFC.Model.Forcing.Ground.TreeShift
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.RouteCol
variable {W A : Structure.{0}} (ZW : W.Models ZF) (ZA : A.Models ZF)
local_alias "KW" => ZF.modelsKP ZW
local_alias "KA" => ZF.modelsKP ZA
local_alias "J" => kp_pair_l KW
local_alias "I" => kp_pair_l KA
set_option maxHeartbeats 2400000

include ZW ZA in
/-- A literal ordinal coding injection and preservation of its ordinal
subsets give exact preservation of all subsets of the original carrier. -/
theorem vp_preserved_carrier_subsets (k : FullMap W A) {X a f : W.Domain}
    (inj : W.IsSetInjectionFromTo J f X a)
    (preserve : ∀ B,A.MemberSubset B (k.map a)→∃ B₀,W.MemberSubset B₀ a∧k.map B₀=B)
    {Y : A.Domain} (ys : A.MemberSubset Y (k.map X)) :
    ∃ Y₀,W.MemberSubset Y₀ X∧k.map Y₀=Y := by
  have fi := image_injection_l (hEN:=ZA.1) (hPN:=KP.exists_pair KA) k.map k.inj k.full inj
  let ko := k.map
  let ma := ko a
  let mf := ko f
  obtainₛ B,br:=⟪i∈ma | ∃x∈Y,rd_entry0_sat_l(x,i,mf)⟫
  have bsub : A.MemberSubset B ma := fun i ib=>((br i).mp ib).1
  obtain ⟨B₀,_,eq⟩ := preserve B bsub
  obtainₛ Y₀,yr:=⟪x∈X | ∃i∈B₀,rd_entry0_sat_l(x,i,f)⟫
  have sub : W.MemberSubset Y₀ X := fun x xy=>((yr x).mp xy).1
  have en x i := image_entry_iff_l k.map k.inj k.full (KP.exists_pair KW) ZA.1 x i f
  refine ⟨Y₀,sub,ZA.1.eq_of_same_members _ _ fun y=>?_⟩
  constructor
  · intro hy
    obtain ⟨x,hx,rfl⟩ := (k.full Y₀ y).mp hy
    obtain ⟨_,i,ib,xi⟩ := (yr x).mp hx
    have ib' : A.mem (k.map i) B := eq ▸ k.mem.mpr ib
    obtain ⟨_,v,vy,vi⟩ := (br (k.map i)).mp ib'
    have same := fi.2 (k.map x) v (k.map i) ((en x i).mp xi) vi
    exact same.symm ▸ vy
  · intro hy
    obtain ⟨x,xx,rfl⟩ := (k.full X y).mp (ys y hy)
    obtain ⟨i,ia,xi⟩ := inj.1.2.2 x xx
    have ib : A.mem (k.map i) B := (br (k.map i)).mpr ⟨k.mem.mpr ia,k.map x,hy,(en x i).mp xi⟩
    exact k.mem.mpr ((yr x).mpr ⟨xx,i,k.mem.mp (eq.symm ▸ ib),xi⟩)

include ZW ZA in
/-- The actual cumulative recursion is transferred by the full map,
because every subset of every earlier level is a subset of the
preserved upper carrier. No external rank induction is used. -/
theorem vp_preserved_rank (k : FullMap W A) {δ X α V : W.Domain}
    (top : V_d J δ X) (rank : V_d J α V) (le : W.MemberSubset α δ)
    (preserve : ∀ Y,A.MemberSubset Y (k.map X)→∃ Y₀,W.MemberSubset Y₀ X∧k.map Y₀=Y) :
    V_d I (k.map α) (k.map V) := by
  obtain ⟨F,hF,root⟩ := rank
  have en (x i G : W.Domain) := image_entry_iff_l k.map k.inj k.full (KP.exists_pair KW) ZA.1 x i G
  have bound β B (bb : Rd_entry_d β B F) : W.MemberSubset B X := by
    have bα : W.mem β α := (hF.1.2.2 β).mpr ⟨B,bb⟩
    exact ZF.v_mono_l J ZW (hF.recursionValue_of_pairMember bα bb) top
      ((v_ordinal_l J top).transitive.memberSubset (le β bα))
  have step {G Y : W.Domain} (rel : W.IsSetRelation J G)
      (sub : ∀ β B,Rd_entry_d β B G→W.MemberSubset B X)
      (old : V_step_d J G Y) : V_step_d I (k.map G) (k.map Y) := by
    intro y
    constructor
    · intro yy
      obtain ⟨y₀,yY,rfl⟩ := (k.full Y y).mp yy
      obtain ⟨β,B,bb,ys⟩ := (old y₀).mp yY
      exact ⟨k.map β,k.map B,(en β B G).mp bb,(image_subset_iff_l k.map k.inj k.full).mpr ys⟩
    · rintro ⟨β,B,bb,ys⟩
      obtain ⟨β₀,B₀,b₀,rfl,rfl⟩ := (image_entries_l k.map k.full rel β B).mp bb
      obtain ⟨y₀,_,rfl⟩ := preserve y (fun t ht=>(image_subset_iff_l k.map k.inj k.full).mpr (sub β₀ B₀ b₀) t (ys t ht))
      exact k.mem.mpr ((old y₀).mpr ⟨β₀,B₀,b₀,(image_subset_iff_l k.map k.inj k.full).mp ys⟩)
  refine ⟨k.map F,⟨image_sequence_l ZW ZA k.map k.inj k.full hF.1,?_⟩,step hF.1.2.1.1 bound root⟩
  intro β hβ B bb
  obtain ⟨β₀,bα,rfl⟩ := (k.full α β).mp hβ
  obtain ⟨β₁,B₀,b₀,eq,rfl⟩ := (image_entries_l k.map k.full hF.1.2.1.1 (k.map β₀) B).mp bb
  obtain rfl := k.inj eq
  obtain ⟨G,cut,st⟩ := hF.2 β₁ bα B₀ b₀
  exact ⟨k.map G,image_restriction_l ZW ZA k.map k.inj k.full hF.1.2.1.1 cut,
    step cut.1 (fun b V v=>bound b V ((cut.2 b V).mp v).2) st⟩

#print axioms vp_preserved_carrier_subsets
#print axioms vp_preserved_rank
end UltimateL.HODSeat.RelativeDegree.Vopenka
