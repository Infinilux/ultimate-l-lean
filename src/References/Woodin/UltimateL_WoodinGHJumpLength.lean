import UltimateL_WoodinGHJumpSeries

/-! Every real set without a homogeneous presentation has Wadge
rank at least κ, given a local norm on κ and closure under each
shorter ordinal-indexed union. No regularity of κ, global selection,
or dichotomy concerning original roots is needed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R θ κ η F P d H i j X Y I : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)

include real ad dc th in
set_option maxHeartbeats 1800000 in
theorem gh_jump_presented (seq : M.IsRecursiveSequence J (GhJump Z w R F P d) H κ)
    (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i)
    (test : GhResponseTest Z w R θ P)
    (fib : ∀ i, M.mem i κ → GhPointclass Z w R θ (fun t => Rd_entry_d t i F))
    (ik : M.mem i κ) (ix : Rd_entry_d i X H) : GhPresented Z w R θ X := by
  apply Classical.byContradiction
  intro no
  obtainₛ D,read := ⟪u ∈ κ | ∃ A, rd_entry0_sat_l(u,A,H) ∧ ¬ GhPresented(w,R,θ,A)⟫ using J
  obtain ⟨u,ud,mn⟩ := KP.mem_minimal_exists_d K ⟨i,(read i).mpr ⟨ik,X,ix,no⟩⟩
  obtain ⟨uk,A,ua,miss⟩ := (read u).mp ud
  obtainₛ L,l := ⟪κ ∪ R⟫
  obtainₛ W,_rel,tab := ⟪v,p ∈ L | ∃ Y, rd_entry0_sat_l(v,Y,H) ∧ GhSignedSelf(w,R,F,P,d,v,Y,p)⟫ using J
  have sub := seq.1.1.transitive.memberSubset uk
  have each v (vu : M.mem v u) : GhPointclass Z w R θ (fun p => Rd_entry_d v p W) := by
    have vk := sub v vu
    obtain ⟨Y,vy⟩ := (seq.1.2.2 v).mp vk
    have py : GhPresented Z w R θ Y :=
      Classical.byContradiction fun n => mn v ((read v).mpr ⟨vk,Y,vy,n⟩) vu
    apply gh_pc_congr Z (gh_pc_signed_self Z real ad dc th test (fib v vk) py d)
    intro p pf
    constructor
    · intro a
      exact (tab v p).mpr ⟨(l v).mpr (.inl vk),
        (l p).mpr (.inr ((real.2 p).mpr (fn0_function_l K pf))),Y,vy,a⟩
    · intro a
      obtain ⟨_,_,B,vb,s⟩ := (tab v p).mp a
      obtain rfl := seq.1.2.1.2 v Y B vy vb
      exact s
  have law := gh_jump_read Z seq uk ua
  apply miss
  apply gh_presented_of_pc Z real (fun p h => ((law p).mp h).1)
  apply gh_pc_congr Z (gh_pc_union Z real (earlier u uk) each)
  intro p pf
  have pr := (real.2 p).mpr (fn0_function_l K pf)
  constructor
  · rintro ⟨v,vu,t⟩
    exact (law p).mpr ⟨pr,v,vu,((tab v p).mp t).2.2⟩
  · intro pa
    obtain ⟨_,v,vu,s⟩ := (law p).mp pa
    exact ⟨v,vu,(tab v p).mpr ⟨(l v).mpr (.inl (sub v vu)),(l p).mpr (.inr pr),s⟩⟩

include real ad dc th in
set_option maxHeartbeats 2400000 in
theorem gh_jump_length {Q α G B δ : M.Domain}
    (finite : Fseq_space_d J w w I) (ko : M.IsOrdinal κ)
    (earlier : ∀ i, M.mem i κ → GhUnionClosed Z w R θ i) (norm : GhLocalNorm Z w R θ κ)
    (rw : RankedWadge (D:=M) w R Q α G) (hb : Rd_entry_d B δ G)
    (miss : ¬ GhPresented Z w R θ B) : M.MemberSubset κ δ := by
  obtain ⟨pow,oa,gn,_,compare⟩ := rw
  obtain ⟨bp,da⟩ := gn.bound_l hb
  rcases KP.ordinal_trichotomy_l K ko (oa.mem da) with rfl|kd|dk
  · exact fun _ => id
  · exact (oa.mem da).transitive.memberSubset kd
  exfalso
  obtain ⟨η,F,_,incl,ff,fo,fib⟩ := gh_norm_point_fibres Z real ad dc th norm
  obtain ⟨P,resp,test⟩ := gh_pc_responses Z real ad dc th (gh_pc_unconditional_top Z real ad dc th)
  obtain ⟨d,e,_,_,tags⟩ := gh_tags Z real
  obtain ⟨H,seq⟩ := gh_jump_series Z w R F P d ko
  have inside i (ik : M.mem i κ) X (ix : Rd_entry_d i X H) : M.mem X Q :=
    (pow X).mpr fun p h => ((gh_jump_read Z seq ik ix p).mp h).1
  obtain ⟨X,dx⟩ := (seq.1.2.2 δ).mp dk
  have xp := inside δ dk X dx
  obtain ⟨r,ra,xr⟩ := gn.2.1 X xp
  have presented := gh_jump_presented Z real ad dc th seq earlier test fib dk dx
  have lt := gh_wadge_strict_of_not_reverse Z real finite (unary_wadge_semilinearity_of_ad Z real ad)
    ((pow X).mp xp) ((pow B).mp bp) (fun red => miss (gh_presented_down Z real ad dc th finite presented red))
  have rd := (compare X xp B bp r ra δ da xr hb).mp lt
  obtainₛ D,bad := ⟪j ∈ κ | ∃ Y, rd_entry0_sat_l(j,Y,H) ∧ ∃ l ∈ j, rd_entry0_sat_l(Y,l,G)⟫
  obtain ⟨j,jd,mn⟩ := KP.mem_minimal_exists_d K ⟨δ,(bad δ).mpr ⟨dk,X,dx,r,rd,xr⟩⟩
  obtain ⟨jk,Y,jy,l,lj,yl⟩ := (bad j).mp jd
  have lk := ko.transitive j jk l lj
  obtain ⟨V,lv⟩ := (seq.1.2.2 l).mp lk
  have vp := inside l lk V lv
  obtain ⟨n,na,vn⟩ := gn.2.1 V vp
  have less := gh_jump_strict Z seq real ad finite ⟨e,tags.ar,tags.br,tags.ab⟩
    ff (fun i ik => fo i (incl i ik)) resp jk jy lj lv
  have nl := (compare V vp Y (inside j jk Y jy) n na l (gn.bound_l yl).2 vn yl).mp less
  exact mn l ((bad l).mpr ⟨lk,V,lv,n,nl,vn⟩) lj

#print axioms gh_jump_presented
#print axioms gh_jump_length
end UltimateL.Intro.RankMarker
