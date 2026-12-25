import UltimateL_WoodinSTSmallCells

/-! At a regular width, a first vertex without any smaller narrow
zone must itself have at least δ children. The original row suffices
if every vertex is already small. Each proper initial segment has
a common bound; no family of charts has been chosen. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {δ γ T E G N F q h R S : M.Domain}

set_predicate GhSTNarrowAt / ghSTNarrowAt_m (T G κ a) in M using Z, Z.1, J :=
  ⟪∃ U, GhNarrow(T,G,κ,U) ∧ a ∈ U⟫

set_predicate GhSTLocal / ghSTLocal_m (δ T G a) in M using Z, Z.1, J :=
  ⟪∃ κ ∈ δ, GhSTNarrowAt(T,G,κ,a)⟫

theorem gh_st_regular_collect (cf : M.IsCofinality J δ δ) (gd : M.mem γ δ)
    (single : ∀ i a b, Rd_entry_d i a h → Rd_entry_d i b h → a=b)
    (each : ∀ i, M.mem i γ → ∃ a, Rd_entry_d i a h ∧ GhSTLocal Z δ T G a) :
    ∃ κ U, M.mem κ δ ∧ M.MemberSubset γ κ ∧ GhNarrow Z T G κ U ∧
      ∀ i, M.mem i γ → ∀ a, Rd_entry_d i a h → M.mem a U := by
  have od := cf.1.1
  obtainₛ P,_rel,read := ⟪i,κ ∈ δ | ∃ a, rd_entry0_sat_l(i,a,h) ∧ GhSTNarrowAt(T,G,κ,a)⟫ using J
  have tot i (ig : M.mem i γ) : ∃ κ, M.mem κ δ ∧ Rd_entry_d i κ P := by
    obtain ⟨a,ia,κ,kd,s⟩ := each i ig
    exact ⟨κ,kd,(read i κ).mpr ⟨od.transitive _ gd _ ig,kd,a,ia,s⟩⟩
  obtain ⟨p,fn,pick⟩ := gh_play_choice Z od ⟨γ,gd⟩ γ tot
  have pf := fn0_function_l K fn
  obtainₛ D,ran := ⟪ranₛ(p)⟫ via pf
  obtain ⟨β,bd,bound⟩ := (cf.range_bounded_of_domain_mem Z J gd pf ran).exists_bound
  obtain ⟨κ,kd,gk,bk⟩ := gh_max_nat Z od gd bd
  obtainₛ U,cut := ⟪a ∈ T | GhSTNarrowAt(T,G,κ,a)⟫
  have nu : GhNarrow Z T G κ U := by
    refine ⟨fun a au => ((cut a).mp au).1,?_⟩
    intro a au b bt ba
    obtain ⟨_,Y,ny,ay⟩ := (cut a).mp au
    obtain ⟨by',idx⟩ := ny.2 a ay b bt ba
    exact ⟨(cut b).mpr ⟨bt,Y,ny,by'⟩,idx⟩
  refine ⟨κ,U,kd,gk,nu,?_⟩
  intro i ig a ia
  obtain ⟨ζ,_,il⟩ := fn.2.1 i ig
  obtain ⟨_,_,b,ib,Y,ny,by'⟩ := (read i ζ).mp (pick i ig ζ il)
  obtain rfl := single i a b ia ib
  have lk : M.MemberSubset ζ κ := by
    rcases bound ζ ((ran _).mpr ⟨i,il⟩) with eq|lt
    · exact eq.symm ▸ bk
    exact fun j jl => bk j ((od.mem bd).transitive ζ lt j jl)
  refine (cut a).mpr ⟨ny.1 _ by',Y,⟨ny.1,?_⟩,by'⟩
  intro c cy d dt dc
  obtain ⟨dy,j,jl,dj⟩ := ny.2 c cy d dt dc
  exact ⟨dy,j,lk _ jl,dj⟩

def GhSTLocalRow (R δ T G N F h : M.Domain) : Prop :=
  (∀ i a b, Rd_entry_d i a h → Rd_entry_d i b h → a=b) ∧
  (∀ i, M.mem i δ → ∃ a, Rd_entry_d i a h ∧ GhSTLocal Z δ T G a) ∧
  ∀ i, M.mem i δ → ∃ x, M.mem x R ∧ GhBooleanRowFirst Z T G N F h x i

set_option maxHeartbeats 2300000 in
theorem gh_st_regular_cut (cf : M.IsCofinality J δ δ)
    (row : GhLocalBooleanRow (M:=M) δ S T E N F q)
    (hit : ∀ i, M.mem i δ → ∃ x, M.mem x R ∧ GhBooleanRowFirst Z T E N F q x i)
    (wf : Wf_rel_d T G)
    (read : ∀ b a, Rd_entry_d b a G ↔ M.mem a T ∧ ∃ x, M.mem x R ∧ GhFirstBooleanChild Z T E N F a b x)
    (sem : ∀ x, M.mem x R → ∀ V, Bsem_d J T E N F x V ↔ Bsem_d J T G N F x V) :
    ∃ h, GhSTLocalRow Z R δ T G N F h := by
  classical
  have od := cf.1.1
  obtainₛ X,cut := ⟪a ∈ T | ¬ GhSTLocal(δ,T,G,a)⟫
  by_cases ne : ∃ a, M.mem a X
  · obtain ⟨a,ax,min⟩ := wf X (fun b bx => ((cut b).mp bx).1) ne
    obtain ⟨at',bad⟩ := (cut a).mp ax
    have below b (bt : M.mem b T) (ba : Rd_entry_d b a G) : GhSTLocal Z δ T G b :=
      Classical.byContradiction fun n => min b ((cut b).mpr ⟨bt,n⟩) ba
    obtain ⟨τ,ot,dom,ran,cmp⟩ := gh_infinitary_numbered Z (G:=G) (a:=a) od row.graph.nodes
    obtainₛ (point) h,fh,law := ⟪i ∈ τ ↦ b ∈ T | GhChildIndex(T,G,a,b,i)⟫ using J
    case unique => exact fun i _ b c bi ci => (cmp b c i i bi ci).1.mpr rfl
    case bound => exact fun i b _ bi => ((ran b).mpr ⟨i,bi⟩).1
    have edge i b (ib : Rd_entry_d i b h) : M.mem b T ∧ Rd_entry_d b a G :=
      (ran b).mpr ⟨i,((law i b).mp ib).2⟩
    have each i (it : M.mem i τ) : ∃ b, Rd_entry_d i b h ∧ GhSTLocal Z δ T G b := by
      obtain ⟨b,bt,ib⟩ := fh.2.2 i it
      exact ⟨b,ib,below b bt (edge i b ib).2⟩
    have wide : M.MemberSubset δ τ := by
      rcases KP.ordinal_trichotomy_l K od ot with eq|lt|gt
      · exact eq ▸ fun _ => id
      · exact ot.transitive.memberSubset lt
      obtain ⟨κ,U,kd,tk,nu,inside⟩ := gh_st_regular_collect Z cf gt fh.1.2 each
      obtainₛ D,add := ⟪U ∪ {a}⟫
      exfalso
      apply bad
      refine ⟨κ,kd,D,⟨fun c cd => ((add c).mp cd).elim (nu.1 c) (fun eq => eq.symm ▸ at'),?_⟩,
        (add a).mpr (.inr rfl)⟩
      intro b bd c ct cb
      rcases (add b).mp bd with bu|rfl
      · obtain ⟨cu,idx⟩ := nu.2 b bu c ct cb
        exact ⟨(add c).mpr (.inl cu),idx⟩
      obtain ⟨j,cj⟩ := (ran c).mp ⟨ct,cb⟩
      have jt := (dom j).mpr ⟨c,cj⟩
      exact ⟨(add c).mpr (.inl (inside j jt c ((law j c).mpr ⟨jt,cj⟩))),j,tk _ jt,cj⟩
    refine ⟨h,fh.1.2,fun i hi => each i (wide i hi),?_⟩
    intro i hi
    obtain ⟨b,_,ib⟩ := fh.2.2 i (wide i hi)
    obtain ⟨_,x,xr,_,_,V,ev,bv,first⟩ := (read b a).mp (edge i b ib).2
    have gv := (sem _ xr V).mp ev
    refine ⟨x,xr,⟨V,gv,b,bv,ib⟩,?_⟩
    intro j ji jy
    obtain ⟨c,ct,jc⟩ := fh.2.2 j (wide j (od.transitive i hi j ji))
    have ca := (edge j c jc).2
    have cb := (cmp c b j i ((law j c).mp jc).2 ((law i b).mp ib).2).2.mpr ji
    obtain ⟨_,_,_,_,ce,_⟩ := (read c a).mp ca
    exact first c cb ct ce ((gh_infinitary_row_hit Z wf fh jc gv).mp jy)
  refine ⟨q,row.single,?_,?_⟩
  · intro i hi
    obtain ⟨a,at',ia⟩ := row.total i hi
    exact ⟨a,ia,Classical.byContradiction fun n => ne ⟨a,(cut a).mpr ⟨at',n⟩⟩⟩
  intro i hi
  obtain ⟨x,xr,⟨V,ev,a,av,ia⟩,first⟩ := hit i hi
  refine ⟨x,xr,⟨V,(sem x xr V).mp ev,a,av,ia⟩,?_⟩
  rintro j ji ⟨W,gw,b,bw,jb⟩
  exact first j ji ⟨W,(sem x xr W).mpr gw,b,bw,jb⟩

#print axioms gh_st_regular_collect
#print axioms gh_st_regular_cut
end UltimateL.Intro.RankMarker
