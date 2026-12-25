import UltimateL_Woodin44ODForcingRead
import YesMetaZFC.Model.Forcing.Extension.GenericSet

/-! Concrete nice names for the two coordinates of the Vopěnka
forcing. The weight relation F is an actual ground set (in particular
it can be the relative-HOD table of cylinder indices). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing UltimateL.Intro
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

include Z
theorem gh_cj_weighted_name {P b : M.Domain} (hb : M.mem b P) (X F : M.Domain) :
    ∃ τ, Name_d M P τ ∧ ∀ s c, Entry_d M s c τ ↔ M.mem c P ∧
      ∃ a, M.mem a X ∧ Check_d M b a s ∧ Rd_entry_d a c F := by
  obtain ⟨S,members,names⟩ := check_image_l Z hb X
  obtain ⟨B,prod⟩ := ZF.exists_cartesianProduct Z J S P
  obtainₛ τ,sep := ⟪q ∈ B | ∃ s c, kpair0_sat_l(q,s,c) ∧ ∃ a ∈ X,
    check_sat_l(b,a,s) ∧ rd_entry0_sat_l(a,c,F)⟫
  refine ⟨τ,(name_unfold_l M (name_ops_l M Z) P τ).mpr ?_,?_⟩
  · intro k kt
    obtain ⟨s,sm,c,cm,ks⟩ := (prod k).mp (((sep k).mp kt).1)
    exact ⟨s,c,ks,cm,names s sm⟩
  · intro s c
    constructor
    · rintro ⟨k,ks,kt⟩
      obtain ⟨kb,s',c',kc,a,ax,check,fc⟩ := (sep k).mp kt
      obtain ⟨rfl,rfl⟩ := J.injective ks kc
      obtain ⟨j,_,d,di,kjd⟩ := (prod k).mp kb
      obtain ⟨rfl,rfl⟩ := J.injective ks kjd
      exact ⟨di,a,ax,check,fc⟩
    · rintro ⟨cp,a,ax,ca,fc⟩
      obtain ⟨k,ks⟩ := J.total s c
      exact ⟨k,ks,(sep k).mpr ⟨(prod k).mpr ⟨s,(members s).mpr ⟨a,ax,ca⟩,c,cp,ks⟩,s,c,ks,a,ax,ca,fc⟩⟩

omit Z in
/-- Equality is tested in the actual outer universe; the weighted
name contains exactly the (literal) old entries activated by G. -/
theorem gh_cj_weighted_name_read {L : Structure.{0}} (W : L.Models ZF)
    {P S z b τ X F : L.Domain} {G : L.Domain → Prop} (O : Cond_order_d L P S z)
    (g : Generic_d L P S z G) (gb : G b)
    (weights : ∀ s c, Entry_d L s c τ ↔ L.mem c P ∧
      ∃ a, L.mem a X ∧ Check_d L b a s ∧ Rd_entry_d a c F)
    (i : FullMap L M) (j : FullMap (extension_l L W P S z G) M)
    (old : ∀ a y, Gval_d L P S z G a y → j.map y=i.map a)
    {r : (extension_l L W P S z G).Domain} (vr : Qval_d L P S z G τ r) :
    ∀ t, M.mem t (j.map r) ↔ ∃ a c, L.mem a X ∧ G c ∧ Rd_entry_d a c F ∧ i.map a=t := by
  intro t
  constructor
  · intro tr
    obtain ⟨y,yr,yt⟩ := (j.full r t).mp tr
    obtain ⟨s,c,sc,cg,sy⟩ := (qval_mem_l O W g vr).mp yr
    obtain ⟨_,a,ax,ca,ac⟩ := (weights s c).mp sc
    exact ⟨a,c,ax,cg,ac,(old a y ⟨b,s,gb,ca,sy⟩).symm.trans yt⟩
  · rintro ⟨a,c,ax,cg,ac,rfl⟩
    obtain ⟨s,ca,ns,_⟩ := zf_check_l L W (g.proper b gb).1 a
    obtain ⟨y,sy⟩ := name_value_l (R:=S) (z:=z) (U:=G) ns
    have yr := (qval_mem_l O W g vr).mpr ⟨s,c,(weights s c).mpr ⟨(g.proper c cg).1,a,ax,ca,ac⟩,cg,sy⟩
    exact (j.full r (i.map a)).mpr ⟨y,yr,old a y ⟨b,s,gb,ca,sy⟩⟩

#print axioms gh_cj_weighted_name
#print axioms gh_cj_weighted_name_read
end UltimateL.Intro.RankMarker


