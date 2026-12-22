import UltimateL_WoodinGHCodingBounds

/-! The gaps between coordinates bound all earlier blocks. Within
one block the next ladder digit bounds the current prefix. Hence
playing a code for a ladder realizes the prescribed joint suprema. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {ω R κ A S D a b x y f C : M.Domain}

/-- Surjective coding of arrays of ordinals with unambiguous digits.
No requirement is made that every real code a full array. -/
structure GhDecoder (ω R κ A D : M.Domain) : Prop where
  unique : ∀ x, M.mem x R → ∀ i, M.mem i A → ∀ n, M.mem n ω → ∀ v w,
    GhDecode (M := M) D x i n v → GhDecode (M := M) D x i n w → v = w
  onto : ∀ T B, Rq_words_d ω κ T → Fn0_d A T B →
    ∃ x, M.mem x R ∧ ∀ i b n v, Rd_entry_d i b B → Rd_entry_d n v b → GhDecode (M := M) D x i n v

include Z in
theorem gh_joint_unique (ord : M.IsOrdinal κ) (af : Fn0_d A κ a) (bf : Fn0_d A κ b)
    (ha : GhJoint (M := M) ω A D x y a) (hb : GhJoint (M := M) ω A D x y b) :
    a = b := by
  apply af.ext_l Z.1 bf
  intro i ia
  obtain ⟨u,uk,iu⟩ := af.2.1 i ia
  obtain ⟨v,vk,iv⟩ := bf.2.1 i ia
  obtain ⟨b₁,c₁⟩ := ha i ia u iu
  obtain ⟨b₂,c₂⟩ := hb i ia v iv
  have eq : u = v := by
    apply Z.1.eq_of_same_members
    intro r
    constructor
    · intro ru
      obtain ⟨n,nw,w,d,rw⟩ := c₁ r ru
      exact (ord.mem vk).transitive w (b₂ n nw w d) r rw
    · intro rv
      obtain ⟨n,nw,w,d,rw⟩ := c₂ r rv
      exact (ord.mem uk).transitive w (b₁ n nw w d) r rw
  exact ⟨u,iu,eq.symm ▸ iv⟩

set_option maxHeartbeats 900000 in
include Z in
theorem gh_play_ladders (hw : M.IsOmega ω) (ord : M.IsOrdinal κ)
    (decoder : GhDecoder (M := M) ω R κ A D) (correct : GhCorrect (M := M) ω κ A S a)
    (inside : GhInside a C) (ff : Fn0_d R R f)
    (club : ∀ z, M.mem z C → ∀ ξ, M.mem ξ z → GhCommonBound (M := M) ω R A S D f ξ z) :
    ∃ x, M.mem x R ∧ ∃ y, M.mem y R ∧ Rd_entry_d x y f ∧
      GhLeads (M := M) ω κ A S D y x ∧ GhJoint (M := M) ω A D x y a := by
  obtain ⟨af,gap,T,B,words,tab,rows⟩ := correct
  obtain ⟨x,xr,play⟩ := decoder.onto T B words tab
  obtain ⟨y,yr,xy⟩ := ff.2.1 x xr
  refine ⟨x,xr,y,yr,xy,?_,?_⟩
  · intro i ia n nw _
    obtain ⟨b,bt,ib⟩ := tab.2.1 i ia
    obtain ⟨v,vk,nv⟩ := ((words b).mp bt).2.1 n nw
    exact ⟨v,vk,play i b n v ib nv⟩
  intro i ia z iz
  have oz := ord.mem (af.bound_l iz).2
  obtain ⟨g,gz,below⟩ := gap i z iz
  obtain ⟨b,bt,ib⟩ := tab.2.1 i ia
  have bf := (words b).mp bt
  obtain ⟨sub,mono,cof⟩ := rows i z b iz ib
  constructor
  · intro n nw v digit
    rcases digit with dx | dy
    · obtain ⟨u,_,nu⟩ := bf.2.1 n nw
      exact decoder.unique x xr i ia n nw u v (play i b n u ib nu) dx ▸ sub n u nu
    obtain ⟨l,sl,lw⟩ := hw.1.2 n nw
    obtain ⟨u,_,lu⟩ := bf.2.1 l lw
    have uz := sub l u lu
    have both : ∃ ξ, M.mem ξ z ∧ M.MemberSubset g ξ ∧ M.MemberSubset u ξ := by
      rcases oz.compare_eq_l Z.1 gz uz with rfl | gu | ug
      · exact ⟨_,gz,fun _ h => h,fun _ h => h⟩
      · exact ⟨u,uz,(oz.mem uz).transitive.memberSubset gu,fun _ h => h⟩
      · exact ⟨g,gz,fun _ h => h,(oz.mem gz).transitive.memberSubset ug⟩
    obtain ⟨ξ,xz,gx,ux⟩ := both
    have th : GhThrough (M := M) ω A S D x i n ξ := by
      intro j ja m mw prior
      rcases prior with ji | ⟨rfl,mn⟩
      · obtain ⟨d,dt,jd⟩ := tab.2.1 j ja
        obtain ⟨w,_,mw'⟩ := ((words d).mp dt).2.1 m mw
        obtain ⟨r,_,jr⟩ := af.2.1 j ja
        have rg := below j r jr ji
        have wr := (rows j r d jr jd).1 m w mw'
        exact ⟨w,gx w ((oz.mem gz).transitive r rg w wr),play j d m w jd mw'⟩
      · obtain ⟨w,_,md⟩ := bf.2.1 m mw
        have ml : M.mem m l := by
          rcases mn with mn|rfl
          · exact (sl m).mpr (.inl mn)
          · exact sl.predecessor_mem
        exact ⟨w,ux w (mono m l w u ml md lu),play _ b m w ib md⟩
    obtain ⟨w,wz,dw⟩ := club z (inside i z iz) ξ xz i ia n nw x xr y yr xy th
    exact decoder.unique y yr i ia n nw w v dw dy ▸ wz
  · intro r rz
    obtain ⟨n,v,nv,rv⟩ := cof r rz
    exact ⟨n,(bf.bound_l nv).1,v,.inl (play i b n v ib nv),rv⟩

#print axioms gh_joint_unique
#print axioms gh_play_ladders
end UltimateL.Intro.RankMarker
