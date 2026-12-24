import UltimateL_WoodinSteelSharpTraceOrdinals
/-! The marked transitive seed, not just the set of reals, is fixed
pointwise after the native ultrapower is collapsed. -/
namespace UltimateL.Intro.RankMarker.SteelCaseTwo
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Intro.Remark44.Bounded
variable {N M : Structure.{0}} (W : N.Models ZF) (Z : M.Models ZF) (ι : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₀" => ZF.modelsKP W
local_alias "J" => kp_pair_l K₀

private theorem chart_members {κ R S : N.Domain} {U : N.Domain → Prop} (u : Nu_filter_d κ U)
    (rows : ∀ P, ∃ i, N.mem i κ ∧ ∃ D, U D ∧ ∀ j, N.mem j D → GhRealSame (M:=N) R P i j)
    {X F : N.Domain} (sub : N.MemberSubset X S) (fn : N.IsSetFunctionFromTo J F R S)
    (onto : N.IsSetSurjectiveOnto J F R S) {q p : (nu_pred_structure_l J u W).Domain}
    (iq : Nu_pred_image_d J u X q) (mem : (nu_pred_structure_l J u W).mem p q) :
    ∃ b, N.mem b X ∧ Nu_pred_image_d J u b p := by
  obtain ⟨g,c,rfl⟩ := iq
  obtain ⟨f,rfl⟩ := Quotient.exists_rep p
  obtain ⟨D,du,good⟩ := mem
  let G := f.graph
  obtainₛ V,v := ⟪κ ∪ R⟫
  obtainₛ P,_pr,read := ⟪i,r ∈ V | ∃ b, rd_entry0_sat_l(i,b,G) ∧ rd_entry0_sat_l(r,b,F)⟫ using J
  obtain ⟨i,_,E,eu,h⟩ := rows P
  obtain ⟨L,lu,ld,le⟩ := u.directed D E du eu
  obtain ⟨j,jl⟩ := u.proper L lu
  obtain ⟨b,z,jb,jz,bz⟩ := good j (ld _ jl)
  obtain rfl := g.function.2 _ _ _ jz (c j (u.bounds L lu _ jl))
  obtain ⟨r,rr,rb⟩ := onto b (sub b bz)
  have ir := (h j (le j jl) r rr).mpr ((read j r).mpr
    ⟨(v j).mpr (.inl (u.bounds L lu j jl)),(v r).mpr (.inr rr),b,jb,rb⟩)
  obtain ⟨a,ca⟩ := nu_const_exists_l J W (κ:=κ) b
  refine ⟨b,bz,a,ca,(nu_pred_class_eq_l J u a f).mpr ⟨E,eu,fun k ke => ?_⟩⟩
  obtain ⟨_,_,z,kz,rz⟩ := (read k r).mp ((h k ke r rr).mp ir)
  exact ⟨b,b,ca k (u.bounds E eu k ke),fn.1.2 r z b rz rb ▸ kz,rfl⟩

variable {S : N.Domain} (rangeS : ∀ y, La_d (M:=M) (ι.map S) y ↔ ∃ x, ι.map x=y)
variable {κ : N.Domain} {U : M.Domain} (ultra : Maximal_d (ℳ:=M) (ι.map κ) U)
local_alias "u" => trace_filter W Z ι ultra
local_alias "P" => nu_pred_structure_l J u W
variable (choice : TraceChoice W κ (fun A => M.mem (ι.map A) U))
variable (v : FullMap (P) M) (vals : ∀ s : Nu_rep_m J κ,
  TraceValue (M:=M) (ι.map S) (ι.map κ) U (ι.map s.graph) (v.map (nu_pred_class_l J u s)))

include rangeS choice vals in
theorem collapse_fixes_seed_point {w R C : N.Domain}
    (rows : ∀ A, ∃ i, N.mem i κ ∧ ∃ D, M.mem (ι.map D) U ∧ ∀ j, N.mem j D → GhRealSame (M:=N) R A i j)
    (real : Baire_d J w R) (cr : N.MemberSubset C R) (seed : Seed (M:=N) C R S)
    {a₀ : N.Domain} (where₀ : N.mem a₀ S ∨ a₀=S)
    {p : (P).Domain} (ip : Nu_pred_image_d J u a₀ p) : v.map p=ι.map a₀ := by
  obtain ⟨F,ff,onto⟩ := seed_surjected_by_reals W real cr seed
  obtainₛ T,readT := ⟪S ∪ {S}⟫
  let Tₒ := ι.map T
  let Sₒ := ι.map S
  let κₒ := ι.map κ
  have subS {x} (hx : N.mem x T) : N.MemberSubset x S :=
    ((readT x).mp hx).elim (fun xs => seed.transitive x xs) (fun eq => eq ▸ fun _ h => h)
  have tr {x} (hx : N.mem x T) y (yx : N.mem y x) : N.mem y T := (readT y).mpr (.inl (subS hx y yx))
  apply Classical.byContradiction
  intro bad
  obtainₛ B,read := ⟪x ∈ Tₒ | ∃ y, TraceShift(Sₒ,κₒ,U,x,y) ∧ ¬ GhEqual(y,x)⟫
  have shift (x : N.Domain) (y : M.Domain) := @shift_reads N M W Z ι Sₒ rangeS κ U ultra choice v vals x y
  obtain ⟨a,ab,low⟩ := KP.mem_minimal_exists_d K ⟨ι.map a₀,(read _).mpr
    ⟨ι.mem.mpr ((readT a₀).mpr where₀),v.map p,(shift _ _).mpr ⟨p,ip,rfl⟩,bad⟩⟩
  obtain ⟨at',y,h,ne⟩ := (read a).mp ab
  obtain ⟨x,xt,rfl⟩ := (ι.full T a).mp at'
  obtain ⟨q,iq,rfl⟩ := (shift x y).mp h
  have ih {b} (bx : N.mem b x) {r : (P).Domain} (ir : Nu_pred_image_d J u b r) : v.map r=ι.map b :=
    Classical.byContradiction fun no => low _ ((read _).mpr ⟨ι.mem.mpr (tr xt b bx),_,(shift _ _).mpr
      ⟨r,ir,rfl⟩,no⟩) (ι.mem.mpr bx)
  apply ne
  apply Z.1.eq_of_same_members
  intro a
  refine (v.full q a).trans ?_
  constructor
  · rintro ⟨r,m,rfl⟩
    obtain ⟨b,bx,ib⟩ := chart_members W u rows (subS xt) ff onto iq m
    exact (ih bx ib).symm ▸ ι.mem.mpr bx
  · intro ax
    obtain ⟨b,bx,rfl⟩ := (ι.full x a).mp ax
    obtain ⟨r,ir⟩ := nu_pred_image_total_l J u W b
    exact ⟨r,(nu_pred_image_member_l J u ir iq).mpr bx,ih bx ir⟩

include rangeS choice vals in
theorem collapse_fixes_seed {w R C : N.Domain}
    (rows : ∀ A, ∃ i, N.mem i κ ∧ ∃ D, M.mem (ι.map D) U ∧ ∀ j, N.mem j D → GhRealSame (M:=N) R A i j)
    (real : Baire_d J w R) (cr : N.MemberSubset C R) (seed : Seed (M:=N) C R S)
    {p : (P).Domain} (ip : Nu_pred_image_d J u S p) : v.map p=ι.map S :=
  collapse_fixes_seed_point W Z ι rangeS ultra choice v vals rows real cr seed (.inr rfl) ip

end UltimateL.Intro.RankMarker.SteelCaseTwo
