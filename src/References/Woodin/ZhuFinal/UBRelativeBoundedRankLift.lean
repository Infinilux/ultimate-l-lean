import UBRelativeBoundedRankTable
namespace UltimateL.HODSeat.RelativeDegree
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree.Vopenka.Strong UltimateL.RouteOrdGame
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K" => ZF.modelsKP Z
local_alias "K0" => ZF.modelsKP W
set_option maxHeartbeats 1800000

/-- If one has captured all outer section classes by old representatives,
the full outer rank table is on exactly the old ordinal. No new class
gets inserted, and all rank comparisons are genuine. -/
theorem relative_bounded_rank_lift
    {R S D F V U X δ k : N.Domain} {U' X' : M.Domain}
    (ords : ∀ a,M.IsOrdinal a→∃ i,e.map i=a)
    (space : RelDegreeSpace R S D) (law : RelMartin R S D U)
    (law' : RelMartin (e.map R) (e.map S) (e.map D) U')
    (ultra : Maximal_d (ℳ:=M) (e.map D) U')
    (secs : RelSectionSet D F V X)
    (secs' : RelSectionSet (e.map D) (e.map F) (e.map V) X')
    (rank : RelBoundedRank W X U δ k)
    (capture : ∀ g,M.mem g X'→∃ h,N.mem h X∧RelEq U' g (e.map h)) :
    ∃ k',RelBoundedRank Z X' U' (e.map δ) k' := by
  have kf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full rank.fn
  have oldsec (g : N.Domain) (gx : N.mem g X) : M.mem (e.map g) X' :=
    (secs' _).mpr (relative_section_image Z W e ((secs g).mp gx))
  have oldfn (g : N.Domain) (gx : N.mem g X) : M.IsSetFunction J (e.map g) :=
    (fn0_function_l K ((secs' _).mp (oldsec g gx)).1).1
  have newfn (g : M.Domain) (gx : M.mem g X') : M.IsSetFunction J g :=
    (fn0_function_l K ((secs' g).mp gx).1).1
  let δ' := e.map δ
  let X0 := e.map X
  let k0 := e.map k
  obtainₛ (point) K',kf',kr := ⟪g ∈ X' ↦ a ∈ δ' | ∃ h ∈ X0,
    RelEq(U',g,h) ∧ rd_entry0_sat_l(h,a,k0)⟫ using J
  case value =>
    intro g gx
    obtain ⟨h,hx,gh⟩ := capture g gx
    obtain ⟨a,aδ,ha⟩ := rank.fn.2.2 h hx
    refine ⟨e.map a,e.mem.mpr aδ,⟨e.map h,e.mem.mpr hx,gh,(entry_image Z W e _ _ _).mp ha⟩,?_⟩
    rintro b ⟨j,jx,gj,jb⟩
    obtain ⟨t,tx,rfl⟩ := (e.full X j).mp jx
    obtain ⟨b0,b0δ,rfl⟩ := (e.full δ b).mp (kf.output_mem_of_pairMember jb)
    have ht := relEq_trans Z ultra.1 (newfn g gx) (relEq_symm gh) gj
    have eq := (relative_section_eq_image Z W e ords space law law').mpr ht
    exact congrArg e.map ((rank.read h t a b0 ha ((entry_image Z W e _ _ _).mpr jb)).1.mpr eq)
  have onto a (aδ : M.mem a (e.map δ)) : ∃ g,M.mem g X'∧Rd_entry_d g a K' := by
    obtain ⟨a0,a0δ,rfl⟩ := (e.full δ a).mp aδ
    obtain ⟨h,hx,ha⟩ := rank.onto a0 a0δ
    have hx' := oldsec h hx
    have fn := fn0_function_l K ((secs' _).mp hx').1
    exact ⟨e.map h,hx',(kr _ _).mpr ⟨hx',e.map h,e.mem.mpr hx,relEq_refl Z ultra.1 fn,
      (entry_image Z W e _ _ _).mp ha⟩⟩
  refine ⟨K',⟨image_ordinal_l e.map e.inj e.full W.1 (fun _=>KP.mem_minimal_exists_d K) rank.ordinal,
    kf',onto,?_⟩⟩
  intro f g a b fa gb
  obtain ⟨fx,h,hx,fh,ha⟩ := (kr f a).mp fa
  obtain ⟨gx,j,jx,gj,jb⟩ := (kr g b).mp gb
  obtain ⟨h0,h0x,rfl⟩ := (e.full X h).mp hx
  obtain ⟨j0,j0x,rfl⟩ := (e.full X j).mp jx
  obtain ⟨a0,a0δ,rfl⟩ := (e.full δ a).mp (kf.output_mem_of_pairMember ha)
  obtain ⟨b0,b0δ,rfl⟩ := (e.full δ b).mp (kf.output_mem_of_pairMember jb)
  have r := rank.read h0 j0 a0 b0 ((entry_image Z W e _ _ _).mpr ha) ((entry_image Z W e _ _ _).mpr jb)
  have eqold := relative_section_eq_image Z W e ords space law law' (g:=h0) (h:=j0)
  have ltold := relative_section_lt_image Z W e ords space law law' (g:=h0) (h:=j0)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro eq
    have hj := eqold.mp (r.1.mp (e.inj eq))
    exact relEq_trans Z ultra.1 (oldfn j0 j0x)
      (relEq_trans Z ultra.1 (oldfn h0 h0x) fh hj) (relEq_symm gj)
  · intro fg
    have hj := relEq_trans Z ultra.1 (newfn g gx)
      (relEq_trans Z ultra.1 (newfn f fx) (relEq_symm fh) fg) gj
    exact congrArg e.map (r.1.mpr (eqold.mpr hj))
  · intro ab
    have hj := ltold.mp (r.2.mp (e.mem.mp ab))
    exact relLt_right Z ultra.1 (oldfn j0 j0x) (relEq_symm gj)
      (relLt_left Z ultra.1 (oldfn h0 h0x) (relEq_symm fh) hj)
  · intro fg
    have hj := relLt_right Z ultra.1 (newfn g gx) gj (relLt_left Z ultra.1 (newfn f fx) fh fg)
    exact e.mem.mpr (r.2.mpr (ltold.mpr hj))

#print axioms relative_bounded_rank_lift
end UltimateL.HODSeat.RelativeDegree
