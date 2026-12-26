import UltimateL_WoodinGHInfinitaryLocal
import UltimateL_WoodinGHContinuous

/-! A continuous inverse image needs only a table of pairs of finite
words. The output is exactly the union of the matching cylinders'
output prefixes, so decoding commutes with full maps. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF) (e : FullMap N M)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)
open UltimateL.Intro.Remark44.Bounded

set_predicate GhPrefixOutput / ghPrefixOutput_m (S C x y) in M using Z.1 :=
  ⟪∀ p, p ∈ y ↔ ∃ s ∈ S, ∃ t ∈ S, rd_entry0_sat_l(s,t,C) ∧ s ⊆ x ∧ p ∈ t⟫

def GhPrefixTable (S C : M.Domain) : Prop :=
  ∀ p, M.mem p C → ∃ s, M.mem s S ∧ ∃ t, M.mem t S ∧ KPair_d M p s t

include Z in
theorem gh_prefix_output_unique {S C x y z : M.Domain}
    (a : GhPrefixOutput (M:=M) S C x y) (b : GhPrefixOutput (M:=M) S C x z) : y=z :=
  Z.1.eq_of_same_members y z fun p => (a p).trans (b p).symm

include Z in
theorem gh_prefix_output_exists (S C x : M.Domain) : ∃ y, GhPrefixOutput (M:=M) S C x y := by
  obtainₛ T,ct := ⟪⋃S⟫
  obtainₛ y,cy := ⟪p ∈ T | ∃ s ∈ S, ∃ t ∈ S, rd_entry0_sat_l(s,t,C) ∧ s ⊆ x ∧ p ∈ t⟫
  refine ⟨y,fun p => (cy p).trans ⟨And.right,fun h => ⟨?_,h⟩⟩⟩
  obtain ⟨_,_,t,ts,_,_,pt⟩ := h
  exact (ct p).mpr ⟨t,ts,pt⟩

include Z W in
theorem gh_prefix_output_up {S C x y : N.Domain} (r : GhPrefixOutput (M:=N) S C x y) :
    GhPrefixOutput (M:=M) (e.map S) (e.map C) (e.map x) (e.map y) := by
  have entry := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  intro p
  constructor
  · intro py
    obtain ⟨a,ay,rfl⟩ := (e.full y p).mp py
    obtain ⟨s,ss,t,ts,st,sx,at'⟩ := (r a).mp ay
    exact ⟨_,e.mem.mpr ss,_,e.mem.mpr ts,(entry s t C).mp st,(image_subset_iff_l e.map e.inj e.full).mpr sx,e.mem.mpr at'⟩
  · rintro ⟨s,ss,t,ts,st,sx,pt⟩
    obtain ⟨a,as',rfl⟩ := (e.full S s).mp ss
    obtain ⟨b,bs,rfl⟩ := (e.full S t).mp ts
    obtain ⟨c,cb,rfl⟩ := (e.full b p).mp pt
    exact e.mem.mpr ((r c).mpr ⟨a,as',b,bs,(entry a b C).mpr st,(image_subset_iff_l e.map e.inj e.full).mp sx,cb⟩)

theorem gh_prefix_table_of_map {w R S h : M.Domain} (real : Baire_d I w R) (fs : Fseq_space_d I w w S)
    (f : Map (M:=M) w R h) :
    ∃ C, GhPrefixTable (M:=M) S C ∧ ∀ x y, Rd_entry_d x y h → GhPrefixOutput (M:=M) S C x y := by
  have con := (gh_continuous_iff_prefix_map Z real fs).mpr f
  obtainₛ C,rel,law := ⟪s,t ∈ S | ∀ x y, rd_entry0_sat_l(x,y,h) → s ⊆ x → t ⊆ y⟫ using I
  refine ⟨C,?_,?_⟩
  · intro p pc
    obtain ⟨s,t,pr⟩ := rel.1 p pc
    obtain ⟨ss,ts,_⟩ := (law s t).mp ⟨p,pr,pc⟩
    exact ⟨s,ss,t,ts,pr⟩
  intro x y xy p
  constructor
  · intro py
    have yf := (real.2 y).mp (con.1.output_mem_of_pairMember xy)
    obtain ⟨i,j,pr⟩ := yf.1.1 p py
    have ij : Rd_entry_d i j y := ⟨p,pr,py⟩
    obtain ⟨n,succ,nw⟩ := real.1.1.2 i (yf.input_mem_of_pairMember ij)
    obtain ⟨t,tf,cut,_⟩ := ds_prefix_l I Z real.1 yf nw
    have ty := (ds_restrict_iff_l I tf yf.1).mp cut
    have ts := (fs t).mpr ⟨n,nw,tf⟩
    obtain ⟨s,ss,sx,cont⟩ := con.2 x y t xy ts ty
    obtain ⟨p',pr',pt⟩ := (cut.2 i j).mpr ⟨succ.predecessor_mem,ij⟩
    exact ⟨s,ss,t,ts,(law s t).mpr ⟨ss,ts,cont⟩,sx,I.unique pr' pr ▸ pt⟩
  · rintro ⟨s,_,t,_,st,sx,pt⟩
    exact ((law s t).mp st).2.2 x y xy sx p pt

/-- Split the output into its two real coordinates before recording
the finite prefix tables. No interleaving convention is needed at read time. -/
theorem gh_prefix_tables_of_split_map {w R S h : M.Domain}
    (real : Baire_d I w R) (fs : Fseq_space_d I w w S) (f : Map (M:=M) w R h) :
    ∃ C D, GhPrefixTable (M:=M) S C ∧ GhPrefixTable (M:=M) S D ∧
      ∀ x u, Rd_entry_d x u h → ∃ y z, M.mem y R ∧ M.mem z R ∧ GhSplit Z w u y z ∧
        GhPrefixOutput (M:=M) S C x y ∧ GhPrefixOutput (M:=M) S D x z := by
  have ff := fn0_function_l K f.1
  have part (A : M.Domain) (af : M.IsSetFunctionFromTo I A w w) :
      ∃ C, GhPrefixTable (M:=M) S C ∧ ∀ x u, Rd_entry_d x u h →
        ∃ y, M.mem y R ∧ Re_d I A u y ∧ GhPrefixOutput (M:=M) S C x y := by
    obtain ⟨r,rf,rr⟩ := rg_exists_l I Z real af
    obtainₛ g,gf,cg := ⟪r ∘ h⟫ via ff,rf
    have read {x y} (xy : Rd_entry_d x y g) : ∃ u, Rd_entry_d x u h ∧ Re_d I A u y := by
      obtain ⟨_,u,xu,uy⟩ := (cg x y).mp xy
      exact ⟨u,xu,((rr u y).mp uy).2⟩
    have cont : Map (M:=M) w R g := by
      refine ⟨fn0_of_function_l K gf,?_⟩
      intro x xr y _ xy i iw
      obtain ⟨u,xu,uy⟩ := read xy
      obtain ⟨j,jw,ij⟩ := af.2.2 i iw
      obtain ⟨n,nw,dec⟩ := f.2 x xr u (ff.output_mem_of_pairMember xu) xu j jw
      refine ⟨n,nw,?_⟩
      intro a ar b _ ab near v iv
      obtain ⟨d,ad,db⟩ := read ab
      obtain ⟨k,ik,kv⟩ := (uy.2 i v).mp iv
      obtain rfl := af.1.2 i j k ij ik
      exact (db.2 i v).mpr ⟨j,ij,dec a ar d (ff.output_mem_of_pairMember ad) ad near v kv⟩
    obtain ⟨C,tab,out⟩ := gh_prefix_table_of_map Z real fs cont
    refine ⟨C,tab,?_⟩
    intro x u xu
    have xr := ff.input_mem_of_pairMember xu
    obtain ⟨y,yr,uy⟩ := rf.2.2 u (ff.output_mem_of_pairMember xu)
    exact ⟨y,yr,((rr u y).mp uy).2,out x y ((cg x y).mpr ⟨xr,u,xu,uy⟩)⟩
  obtain ⟨L,H,clock⟩ := gh_clock_exists Z real.1
  obtain ⟨C,tc,left⟩ := part L clock.turns.left.1
  obtain ⟨D,td,right⟩ := part H clock.turns.right.1
  refine ⟨C,D,tc,td,?_⟩
  intro x u xu
  obtain ⟨y,yr,uy,a⟩ := left x u xu
  obtain ⟨z,zr,uz,b⟩ := right x u xu
  exact ⟨y,z,yr,zr,⟨L,H,⟨clock.turns.left.1,clock.turns.right.1,clock.left_read,clock.right_read⟩,uy,uz⟩,a,b⟩

#print axioms gh_prefix_tables_of_split_map
end UltimateL.Intro.RankMarker
