import UltimateL_WoodinGHNormRetagControl
import UltimateL_WoodinGHNormPackedOracle

/-! Retag a genuine packed oracle by an involution of all Baire space.
The tag-f lane is fixed pointwise; the old tag-g marker is carried to
the new marker.  Thus the original and retagged sets have mutual
continuous reductions even if other lanes of the original are not empty. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 3200000

include Z in
theorem gh_norm_swap_pair_second {w f g m n u a b x y : M.Domain}
    (idx : Kc_index_d J w f g)
    (mf : Fn0_d w w m) (nf : Fn0_d w w n) (uf : Fn0_d w w u)
    (pa : GhCodePair w f g m g a) (pb : GhCodePair w f g n g b)
    (px : GhCodePair w f g u g x) (sw : GhNormSwapReal (M:=M) w a b x y) :
    ∃ v, Fn0_d w w v ∧ GhCodePair w f g v g y := by
  obtain ⟨v,r,vf,rf,py⟩ := gh_unpair_real Z idx sw.1
  have eq : r=g := by
    apply rf.ext_l Z.1 idx.snd
    intro i iw
    obtain ⟨G,gw,ig⟩ := idx.snd.2.1 i iw
    obtain ⟨R,rw,ir⟩ := rf.2.1 i iw
    obtain ⟨V,vw,iv⟩ := vf.2.1 i iw
    obtain ⟨M₀,mw,im⟩ := mf.2.1 i iw
    obtain ⟨N₀,nw,in₀⟩ := nf.2.1 i iw
    obtain ⟨U,uw,iu⟩ := uf.2.1 i iw
    obtain ⟨e,ew,ie⟩ := sw.1.2.1 i iw
    obtain ⟨A,B,d,ia,ib,ix,test⟩ := (sw.2 i iw e ew).mp ie
    have ag := (pa.2 i iw M₀ mw G gw A (pa.1.bound_l ia).2 im ig ia).2
    have bg := (pb.2 i iw N₀ nw G gw B (pb.1.bound_l ib).2 in₀ ig ib).2
    have dg := (px.2 i iw U uw G gw d (px.1.bound_l ix).2 iu ig ix).2
    have eg : Rd_entry_d e G g := by
      rcases test with ⟨_,eq⟩|⟨_,_,eq⟩|⟨_,_,eq⟩
      · exact eq.symm ▸ bg
      · exact eq.symm ▸ ag
      · exact eq.symm ▸ dg
    have er := (py.2 i iw V vw R rw e ew iv ir ie).2
    exact ⟨R,ir,((fn0_function_l K idx.snd).1.2 e R G er eg).symm ▸ ig⟩
  exact ⟨v,vf,eq ▸ py⟩

include Z in
theorem gh_norm_retag_lanes {w R f g H m n : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (hr : M.MemberSubset H R) (mr : M.mem m R) (nr : M.mem n R)
    (marked : ∀ u, M.mem u R →
      (u=m ↔ ∃ c, M.mem c H ∧ GhCodePair w f g u g c)) :
    ∃ H', M.MemberSubset H' R ∧ Reduces (M:=M) w R H H' ∧ Reduces (M:=M) w R H' H ∧
      (∀ u, M.mem u R → ((∃ c, M.mem c H' ∧ GhCodePair w f g u f c) ↔
        ∃ c, M.mem c H ∧ GhCodePair w f g u f c)) ∧
      ∀ u, M.mem u R → (u=n ↔ ∃ c, M.mem c H' ∧ GhCodePair w f g u g c) := by
  have rf x (xr : M.mem x R) := fn0_of_function_l K ((real.2 x).mp xr)
  have fr x (xf : Fn0_d w w x) := (real.2 x).mpr (fn0_function_l K xf)
  obtain ⟨a,pa⟩ := gh_codePair_exists Z real.1 idx (rf m mr) idx.snd
  obtain ⟨b,pb⟩ := gh_codePair_exists Z real.1 idx (rf n nr) idx.snd
  have ar := fr a pa.1
  have br := fr b pb.1
  have different : ∃ j F G, M.mem j w ∧ Rd_entry_d j F f ∧ Rd_entry_d j G g ∧ F≠G := by
    apply Classical.byContradiction
    intro no
    apply gh_index_distinct Z real.1 idx
    apply idx.fst.ext_l Z.1 idx.snd
    intro i iw
    obtain ⟨F,_,fi⟩ := idx.fst.2.1 i iw
    obtain ⟨G,_,gi⟩ := idx.snd.2.1 i iw
    have eq : F=G := Classical.byContradiction fun ne => no ⟨i,F,G,iw,fi,gi,ne⟩
    exact ⟨F,fi,eq.symm ▸ gi⟩
  obtain ⟨j,F,G,jw,jf,jg,fg⟩ := different
  obtainₛ C,cr := ⟪d ∈ w | rd_entry0_sat_l(d,G,g)⟫ using J
  have gate_g {u x} (ur : M.mem u R) (pair : GhCodePair w f g u g x) :
      GhNormSwapGate (M:=M) j C x := by
    obtain ⟨U,uw,ju⟩ := (rf u ur).2.1 j jw
    obtain ⟨d,dw,jd⟩ := pair.1.2.1 j jw
    exact ⟨d,(cr d).mpr ⟨dw,(pair.2 j jw U uw G (idx.snd.bound_l jg).2 d dw ju jg jd).2⟩,jd⟩
  have nogate_f {u x} (ur : M.mem u R) (pair : GhCodePair w f g u f x) :
      ¬ GhNormSwapGate (M:=M) j C x := by
    rintro ⟨d,dc,jd⟩
    obtain ⟨U,uw,ju⟩ := (rf u ur).2.1 j jw
    have gg := (pair.2 j jw U uw F (idx.fst.bound_l jf).2 d ((cr d).mp dc).1 ju jf jd).2
    exact fg ((fn0_function_l K idx.snd).1.2 d F G gg ((cr d).mp dc).2)
  have aC d (jd : Rd_entry_d j d a) : M.mem d C := by
    obtain ⟨v,vc,jv⟩ := gate_g mr pa
    exact ((fn0_function_l K pa.1).1.2 j v d jv jd) ▸ vc
  have bC d (jd : Rd_entry_d j d b) : M.mem d C := by
    obtain ⟨v,vc,jv⟩ := gate_g nr pb
    exact ((fn0_function_l K pb.1).1.2 j v d jv jd) ▸ vc
  obtain ⟨h,hm,read⟩ := gh_norm_controlled_swap_map Z real ar br jw (C:=C)
  have sym x y (xy : Rd_entry_d x y h) : Rd_entry_d y x h := by
    obtain ⟨xr,yr,sw⟩ := (read x y).mp xy
    exact (read y x).mpr ⟨yr,xr,gh_norm_control_symm Z pa.1 pb.1 (rf x xr) jw aC bC sw⟩
  have ab : Rd_entry_d a b h := (read a b).mpr ⟨ar,br,.inl ⟨gate_g mr pa,gh_norm_swap_marker Z pa.1 pb.1⟩⟩
  have ba := sym a b ab
  obtainₛ H',hp := ⟪x ∈ R | ∃ y ∈ H, rd_entry0_sat_l(x,y,h)⟫ using J
  have hsub : M.MemberSubset H' R := fun x xh => ((hp x).mp xh).1
  have law x y (xy : Rd_entry_d x y h) : M.mem x H' ↔ M.mem y H := by
    constructor
    · intro xh
      obtain ⟨_,z,zh,xz⟩ := (hp x).mp xh
      exact ((fn0_function_l K hm.1).1.2 x z y xz xy) ▸ zh
    · intro yh
      exact (hp x).mpr ⟨(hm.1.bound_l xy).1,y,yh,xy⟩
  refine ⟨H',hsub,⟨h,hm,fun x _ y _ xy => (law y x (sym x y xy)).symm⟩,
    ⟨h,hm,fun x _ y _ xy => law x y xy⟩,?_,?_⟩
  · intro u ur
    constructor
    · rintro ⟨x,xh,pair⟩
      have xx := (read x x).mpr ⟨hsub x xh,hsub x xh,.inr ⟨nogate_f ur pair,rfl⟩⟩
      exact ⟨x,(law x x xx).mp xh,pair⟩
    · rintro ⟨x,xh,pair⟩
      have xx := (read x x).mpr ⟨hr x xh,hr x xh,.inr ⟨nogate_f ur pair,rfl⟩⟩
      exact ⟨x,(law x x xx).mpr xh,pair⟩
  · intro u ur
    constructor
    · rintro rfl
      obtain ⟨c,ch,pc⟩ := (marked m mr).mp rfl
      have eq := gh_pair_unique Z idx (rf m mr) idx.snd pc pa
      exact ⟨b,(law b a ba).mpr (eq ▸ ch),pb⟩
    · rintro ⟨x,xh,pair⟩
      obtain ⟨y,yr,xy⟩ := hm.1.2.1 x (hsub x xh)
      have sw : GhNormSwapReal (M:=M) w a b x y := by
        rcases ((read x y).mp xy).2.2 with ⟨_,sw⟩|⟨no,_⟩
        · exact sw
        · exact (no (gate_g ur pair)).elim
      obtain ⟨v,vf,py⟩ := gh_norm_swap_pair_second Z idx (rf m mr) (rf n nr) (rf u ur) pa pb pair sw
      have vh := (marked v (fr v vf)).mpr ⟨y,(law x y xy).mp xh,py⟩
      rw [vh] at py
      have eq := gh_pair_unique Z idx (rf m mr) idx.snd py pa
      have xa : Rd_entry_d x a h := eq ▸ xy
      have xb := (fn0_function_l K hm.1).1.2 a x b (sym x a xa) ab
      exact (gh_codePair_inj Z idx (rf u ur) idx.snd (rf n nr) idx.snd (xb ▸ pair) pb).1

#print axioms gh_norm_swap_pair_second
#print axioms gh_norm_retag_lanes
end UltimateL.Intro.RankMarker
