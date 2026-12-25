import UltimateL_WoodinSTFibreMinimum

/-! Compute actual quotient ranks from all real codes. Pointed codes
recover every member of the full mod-cone quotient, even when the
original product representative obeys its bound only almost everywhere.
The comparison remains the quotient's own strict order. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ S D μ κ z W V H γ q C P i c d a b f h F t : M.Domain}

theorem gh_st_hits_preserve (ultra : FilterZF.Maximal_d (ℳ:=M) D μ)
    (prod : GhLarsonOmegaTwoProduct Z w S R D μ κ z W V H γ q)
    (rows : GhSTLocalRows (M:=M) w S R V P)
    (hit : GhSTHits (M:=M) R S μ P C f c i) (read : GhSTReads (M:=M) S R D C P c i h)
    (fa : Rd_entry_d f a q) (hb : Rd_entry_d h b q) : a=b := by
  obtain ⟨⟨B,bu,meets⟩,ok⟩ := hit
  have hf := ((prod.family h).mp (prod.ordinal.function.input_mem_of_pairMember hb)).1
  apply (prod.ordinal.read _ _ _ _ fa hb).1.mpr
  refine ⟨B,bu,?_⟩
  intro d db
  have dd := ultra.1.1 B bu d db
  obtain ⟨x,xr,dx,cx⟩ := meets _ db
  obtain ⟨v,vk,dv⟩ := hf.2.1 _ dd
  obtain ⟨⟨y,⟨yr,dy,choice⟩,yv⟩,_⟩ := (read d dd v).mp dv
  obtain ⟨u,yu,du⟩ := ok _ _ yr dy (choice.resolve_right fun no => no ⟨x,xr,dx,cx⟩)
  obtain rfl := rows.unique _ _ _ _ yu yv
  exact ⟨_,vk,du,dv⟩

theorem gh_st_read_agree (ultra : FilterZF.Maximal_d (ℳ:=M) D μ)
    (prod : GhLarsonOmegaTwoProduct Z w S R D μ κ z W V H γ q)
    (p : GhSTReads (M:=M) S R D C P c i f) (r : GhSTReads (M:=M) S R D C P c i h)
    (fa : Rd_entry_d f a q) (hb : Rd_entry_d h b q) : a=b := by
  have ff := ((prod.family f).mp (prod.ordinal.function.input_mem_of_pairMember fa)).1
  apply (prod.ordinal.read _ _ _ _ fa hb).1.mpr
  refine ⟨D,ultra.1.2.1,?_⟩
  intro d dd
  obtain ⟨v,vk,dv⟩ := ff.2.1 _ dd
  exact ⟨v,vk,dv,(r _ dd _).mpr ((p _ dd _).mp dv)⟩

def GhSTRealProduct (w S R D C P H γ q F : M.Domain) : Prop :=
  M.IsSetFunctionFromTo J F R γ ∧ M.IsSetSurjectiveOnto J F R γ ∧
  ∀ t c i f, M.mem t R → GhSplit Z w t c i → M.mem f H →
    GhSTReads (M:=M) S R D C P c i f → ∀ a, Rd_entry_d t a F ↔ Rd_entry_d f a q

set_option maxHeartbeats 2600000 in
theorem gh_st_real_product (real : Baire_d J w R)
    (degrees : GhSDegrees S R D) (ultra : FilterZF.Maximal_d (ℳ:=M) D μ)
    (prod : GhLarsonOmegaTwoProduct Z w S R D μ κ z W V H γ q)
    (rows : GhSTLocalRows (M:=M) w S R V P)
    (cover : ∀ f, M.mem f H → ∃ c i, M.mem c R ∧ M.mem i R ∧ GhSTHits (M:=M) R S μ P C f c i) :
    ∃ F, GhSTRealProduct Z w S R D C P H γ q F := by
  obtainₛ (point) F,ff,law := ⟪t ∈ R ↦ a ∈ γ | ∃ c i, GhSplit(w,t,c,i) ∧ ∃ f ∈ H,
    GhSTReads(S,R,D,C,P,c,i,f) ∧ rd_entry0_sat_l(f,a,q)⟫ using J
  case value =>
    intro t tr
    obtain ⟨l,r,co,spl⟩ := gh_coordinates_split Z real
    have tf := fn0_of_function_l K ((real.2 t).mp tr)
    have ir := (real.2 _).mpr (fn0_function_l K (co.2.1.2.2 _ tf))
    obtain ⟨f,fh,read⟩ := gh_st_reader_exists Z degrees ultra prod rows C (l t) ir
    obtain ⟨a,ag,fa⟩ := prod.ordinal.function.2.2 _ fh
    refine ⟨a,ag,⟨_,_,spl _ tf,f,fh,read,fa⟩,?_⟩
    rintro b ⟨c',i',split',h,_,r',hb⟩
    obtain ⟨eq₁,eq₂⟩ := gh_split_eq Z real.1 (spl _ tf) split'
    subst c' i'
    exact gh_st_read_agree Z ultra prod read r' fa hb
  refine ⟨F,ff,?_,?_⟩
  · intro a ag
    obtain ⟨f,fh,fa⟩ := prod.ordinal.onto _ ag
    obtain ⟨c,i,cr,ir,hit⟩ := cover _ fh
    obtain ⟨h,hh,read⟩ := gh_st_reader_exists Z degrees ultra prod rows C c ir
    obtain ⟨b,_,hb⟩ := prod.ordinal.function.2.2 _ hh
    obtain rfl := gh_st_hits_preserve Z ultra prod rows hit read fa hb
    obtain ⟨t,tr,spl⟩ := gh_split_pair Z real cr ir
    exact ⟨t,tr,(law t _).mpr ⟨tr,c,i,spl,h,hh,read,hb⟩⟩
  intro t c i f tr split fh read a
  refine ⟨?_,fun fa => (law t a).mpr ⟨tr,c,i,split,f,fh,read,fa⟩⟩
  intro ta
  obtain ⟨b,_,fb⟩ := prod.ordinal.function.2.2 _ fh
  have tb := (law t b).mpr ⟨tr,c,i,split,f,fh,read,fb⟩
  exact (ff.1.2 _ _ _ tb ta) ▸ fb

#print axioms gh_st_hits_preserve
#print axioms gh_st_read_agree
#print axioms gh_st_real_product
end UltimateL.Intro.RankMarker
