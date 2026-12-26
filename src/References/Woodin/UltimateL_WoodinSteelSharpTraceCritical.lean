import UltimateL_WoodinSteelSharpTraceRange
import UltimateL_WoodinGHScottLeast
/-! The actual ordinal fibres below the comparison measurable are constant in the
native ultrapower, even though the outer measure does not belong to the source. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (ι : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀
variable {κ : N.Domain} {U : M.Domain} (ultra : Maximal_d (ℳ:=M) (ι.map κ) U)
local_alias "u" => trace_filter W Z ι ultra
local_alias "P" => nu_pred_structure_l J u W

theorem small_ordinal_members (ok : N.IsOrdinal κ)
    (cc : Ed_complete_d (M:=M) (ι.map κ) (ι.map κ) U)
    {a : N.Domain} (ak : N.mem a κ) {p q : (P).Domain}
    (iq : Nu_pred_image_d J u a q) (pq : (P).mem p q) :
    ∃ b, N.mem b a ∧ Nu_pred_image_d J u b p := by
  obtain ⟨g,c,rfl⟩ := iq
  obtain ⟨f,rfl⟩ := Quotient.exists_rep p
  obtain ⟨D,du,yes⟩ := pq
  have ent := image_entry_iff_l ι.map ι.inj ι.full (KP.exists_pair K₀) Z.1
  have hits (i) (id : N.mem i D) : ∃ b, N.mem b a ∧ Rd_entry_d i b f.graph := by
    obtain ⟨b,z,ib,iz,bz⟩ := yes i id
    obtain rfl := g.function.2 i z a iz (c i (u.bounds D du i id))
    exact ⟨b,bz,ib⟩
  have ord := (KP.kp_ord_image_l K₀ K ι.map ι.inj ι.full).mp ok
  obtain ⟨y,ya,E,eu,ce⟩ := gh_small_fiber Z ultra ord cc (ι.map a) (ι.mem.mpr ak)
    (image_rep W Z ι f) (ι.map D) du (fun z zd => by
      obtain ⟨i,id,rfl⟩ := (ι.full D z).mp zd
      obtain ⟨b,ba,ib⟩ := hits i id
      exact ⟨ι.map b,ι.mem.mpr ba,(ent _ _ _).mp ib⟩)
  obtain ⟨b,ba,rfl⟩ := (ι.full a y).mp ya
  let F := f.graph
  obtainₛ B,read := ⟪i ∈ κ | rd_entry0_sat_l(i,b,F)⟫
  have bu : M.mem (ι.map B) U := ultra.1.2.2.1 E _ eu (by
    intro z ze
    obtain ⟨i,ik,rfl⟩ := (ι.full κ z).mp (ultra.1.1 E eu z ze)
    exact ι.mem.mpr ((read i).mpr ⟨ik,(ent i b _).mpr (ce _ ze)⟩)) (by
    intro z zb
    obtain ⟨i,ib,rfl⟩ := (ι.full B z).mp zb
    exact ι.mem.mpr (((read i).mp ib).1))
  obtain ⟨t,ct⟩ := nu_const_exists_l J W (κ:=κ) b
  exact ⟨b,ba,t,ct,(nu_pred_class_eq_l J u t f).mpr
    ⟨B,bu,fun i hi => ⟨b,b,ct i (((read i).mp hi).1),((read i).mp hi).2,rfl⟩⟩⟩

variable {S : N.Domain} (rangeS : ∀ y, La_d (M:=M) (ι.map S) y ↔ ∃ x, ι.map x=y)
variable (choice : TraceChoice W κ (fun A => M.mem (ι.map A) U))
variable (v : FullMap (P) M) (vals : ∀ s : Nu_rep_m J κ,
  TraceValue (M:=M) (ι.map S) (ι.map κ) U (ι.map s.graph) (v.map (nu_pred_class_l J u s)))

include rangeS choice vals in
theorem collapse_fixes_short_ordinal (ok : N.IsOrdinal κ)
    (cc : Ed_complete_d (M:=M) (ι.map κ) (ι.map κ) U)
    {a₀ : N.Domain} (ak₀ : N.mem a₀ κ)
    {p : (P).Domain} (ip : Nu_pred_image_d J u a₀ p) : v.map p=ι.map a₀ := by
  let Sₒ := ι.map S
  let κₒ := ι.map κ
  apply Classical.byContradiction
  intro bad
  obtainₛ B,read := ⟪x ∈ κₒ | ∃ y, TraceShift(Sₒ,κₒ,U,x,y) ∧ ¬ GhEqual(y,x)⟫
  have shift (x : N.Domain) (y : M.Domain) := @shift_reads N M W Z ι Sₒ rangeS κ U ultra choice v vals x y
  obtain ⟨a,ab,low⟩ := KP.mem_minimal_exists_d K ⟨ι.map a₀,(read _).mpr
    ⟨ι.mem.mpr ak₀,v.map p,(shift _ _).mpr ⟨p,ip,rfl⟩,bad⟩⟩
  obtain ⟨ak,y,h,ne⟩ := (read a).mp ab
  obtain ⟨x,xk,rfl⟩ := (ι.full κ a).mp ak
  obtain ⟨q,iq,rfl⟩ := (shift x y).mp h
  have ih {b} (bx : N.mem b x) {r : (P).Domain} (ir : Nu_pred_image_d J u b r) : v.map r=ι.map b :=
    Classical.byContradiction fun no => low _ ((read _).mpr ⟨ι.mem.mpr (ok.transitive x xk b bx),_,
      (shift _ _).mpr ⟨r,ir,rfl⟩,no⟩) (ι.mem.mpr bx)
  apply ne
  apply Z.1.eq_of_same_members
  intro t
  refine (v.full q t).trans ?_
  constructor
  · rintro ⟨r,m,rfl⟩
    obtain ⟨b,bx,ib⟩ := small_ordinal_members W Z ι ultra ok cc xk iq m
    exact (ih bx ib).symm ▸ ι.mem.mpr bx
  · intro tx
    obtain ⟨b,bx,rfl⟩ := (ι.full x t).mp tx
    obtain ⟨r,ir⟩ := nu_pred_image_total_l J u W b
    exact ⟨r,(nu_pred_image_member_l J u ir iq).mpr bx,ih bx ir⟩

end UltimateL.Intro.RankMarker.SteelCaseTwo
