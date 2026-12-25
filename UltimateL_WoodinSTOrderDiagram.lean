import UltimateL_WoodinSTCanonicalSupport

/-! Relabel using the actual order rank of the least closed support.
All four transported fields are singled out by internal formulas, not
an externally chosen enumeration of a family of sets of ordinals. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {T G N F S γ h Y ρ r H L B Q : M.Domain}

set_predicate GhSTOrderDiagram / ghSTOrderDiagram_m (G N F γ h r H L B Q) in M :=
  ⟪(∀ t, t ∈ H ↔ ∃ v u b a, kpair0_sat_l(t,v,u) ∧ rd_entry0_sat_l(b,v,r) ∧
       rd_entry0_sat_l(a,u,r) ∧ rd_entry0_sat_l(b,a,G)) ∧
    (∀ u, u ∈ L ↔ ∃ a ∈ N, rd_entry0_sat_l(a,u,r)) ∧
    (∀ t, t ∈ B ↔ ∃ u s a, kpair0_sat_l(t,u,s) ∧ rd_entry0_sat_l(a,u,r) ∧ rd_entry0_sat_l(a,s,F)) ∧
    ∀ t, t ∈ Q ↔ ∃ i ∈ γ, ∃ u a, kpair0_sat_l(t,i,u) ∧ rd_entry0_sat_l(i,a,h) ∧ rd_entry0_sat_l(a,u,r)⟫

include Z in
theorem gh_st_order_diagram_unique {H' L' B' Q' : M.Domain}
    (p : GhSTOrderDiagram (M:=M) G N F γ h r H L B Q)
    (s : GhSTOrderDiagram (M:=M) G N F γ h r H' L' B' Q') :
    H=H' ∧ L=L' ∧ B=B' ∧ Q=Q' :=
  ⟨Z.1.eq_of_same_members _ _ (fun t => (p.1 t).trans (s.1 t).symm),
   Z.1.eq_of_same_members _ _ (fun u => (p.2.1 u).trans (s.2.1 u).symm),
   Z.1.eq_of_same_members _ _ (fun t => (p.2.2.1 t).trans (s.2.2.1 t).symm),
   Z.1.eq_of_same_members _ _ (fun t => (p.2.2.2 t).trans (s.2.2.2 t).symm)⟩

set_option maxHeartbeats 1700000 in
theorem gh_st_order_diagram_exists (N : M.Domain)
    (labels : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s S)
    (rank : GhSTSupportRank Z T G h γ Y ρ r) :
    ∃ H L B Q, GhSTOrderDiagram (M:=M) G N F γ h r H L B Q := by
  have f := rank.2.2.1.1.1
  obtainₛ P,p := ⟪ρ × ρ⟫ using J
  obtainₛ A,a := ⟪ρ × S⟫ using J
  obtainₛ D,d := ⟪γ × ρ⟫ using J
  obtainₛ H,ch := ⟪t ∈ P | ∃ v u b a, kpair0_sat_l(t,v,u) ∧ rd_entry0_sat_l(b,v,r) ∧
       rd_entry0_sat_l(a,u,r) ∧ rd_entry0_sat_l(b,a,G)⟫
  obtainₛ L,cl := ⟪u ∈ ρ | ∃ a ∈ N, rd_entry0_sat_l(a,u,r)⟫
  obtainₛ B,cb := ⟪t ∈ A | ∃ u s a, kpair0_sat_l(t,u,s) ∧ rd_entry0_sat_l(a,u,r) ∧ rd_entry0_sat_l(a,s,F)⟫
  obtainₛ Q,cq := ⟪t ∈ D | ∃ i ∈ γ, ∃ u a, kpair0_sat_l(t,i,u) ∧ rd_entry0_sat_l(i,a,h) ∧ rd_entry0_sat_l(a,u,r)⟫
  refine ⟨H,L,B,Q,fun t => ⟨fun th => ((ch t).mp th).2,?_⟩,fun u => ⟨fun ul => ((cl u).mp ul).2,?_⟩,
    fun t => ⟨fun tb => ((cb t).mp tb).2,?_⟩,fun t => ⟨fun tq => ((cq t).mp tq).2,?_⟩⟩
  · rintro ⟨v,u,b,c,pr,bv,cu,bc⟩
    exact (ch t).mpr ⟨(p t).mpr ⟨v,f.output_mem_of_pairMember bv,u,f.output_mem_of_pairMember cu,pr⟩,
      v,u,b,c,pr,bv,cu,bc⟩
  · rintro ⟨c,cn,cu⟩
    exact (cl u).mpr ⟨f.output_mem_of_pairMember cu,c,cn,cu⟩
  · rintro ⟨u,s,c,pr,cu,cs⟩
    have ct := rank.1.1.1 c (f.input_mem_of_pairMember cu)
    exact (cb t).mpr ⟨(a t).mpr ⟨u,f.output_mem_of_pairMember cu,s,labels c s ct cs,pr⟩,u,s,c,pr,cu,cs⟩
  · rintro ⟨i,ig,u,c,pr,ic,cu⟩
    exact (cq t).mpr ⟨(d t).mpr ⟨i,ig,u,f.output_mem_of_pairMember cu,pr⟩,i,ig,u,c,pr,ic,cu⟩

set_option maxHeartbeats 2500000 in
theorem gh_st_order_diagram_sound (og : M.IsOrdinal γ) (wf : Wf_rel_d T G)
    (labels : ∀ a s, M.mem a T → Rd_entry_d a s F → M.mem s S)
    (single : ∀ i a b, Rd_entry_d i a h → Rd_entry_d i b h → a=b)
    (total : ∀ i, M.mem i γ → ∃ a, Rd_entry_d i a h)
    (rank : GhSTSupportRank Z T G h γ Y ρ r)
    (code : GhSTOrderDiagram (M:=M) G N F γ h r H L B Q) :
    GhSmallDiagram (M:=M) ρ S ρ H L B ∧ M.IsSetFunctionFromTo J Q γ ρ ∧
    ∀ x i, M.mem i γ → (GhBooleanRowFirst Z ρ H L B Q x i ↔ GhBooleanRowFirst Z T G N F h x i) := by
  have cl := rank.1.1
  have onto := rank.2.2.1.2
  have inj := rank.2.2.1.1
  have f := inj.1
  have mem {a u} (au : Rd_entry_d a u r) : M.mem a T := cl.1 a (f.input_mem_of_pairMember au)
  obtain ⟨ch,n,cb,cq⟩ := code
  have edge {b v a u} (bv : Rd_entry_d b v r) (au : Rd_entry_d a u r) :
      Rd_entry_d v u H ↔ Rd_entry_d b a G := by
    constructor
    · rintro ⟨t,pr,th⟩
      obtain ⟨_,_,c,d,pr',cv,du,cd⟩ := (ch t).mp th
      obtain ⟨rfl,rfl⟩ := J.injective pr pr'
      obtain rfl := inj.2 b c _ bv cv
      obtain rfl := inj.2 a d _ au du
      exact cd
    intro ba
    obtain ⟨t,pr⟩ := J.total v u
    exact ⟨t,pr,(ch t).mpr ⟨v,u,b,a,pr,bv,au,ba⟩⟩
  have neg {a u} (au : Rd_entry_d a u r) : M.mem u L ↔ M.mem a N := by
    refine ⟨?_,fun an => (n u).mpr ⟨a,an,au⟩⟩
    intro ul
    obtain ⟨b,bn,bu⟩ := (n u).mp ul
    exact inj.2 _ _ _ bu au ▸ bn
  have leaf {a u} (au : Rd_entry_d a u r) s : Rd_entry_d u s B ↔ Rd_entry_d a s F := by
    constructor
    · rintro ⟨t,pr,tb⟩
      obtain ⟨_,_,b,pr',bu,bs⟩ := (cb t).mp tb
      obtain ⟨rfl,rfl⟩ := J.injective pr pr'
      obtain rfl := inj.2 a b _ au bu
      exact bs
    intro as'
    obtain ⟨t,pr⟩ := J.total u s
    exact ⟨t,pr,(cb t).mpr ⟨u,s,a,pr,au,as'⟩⟩
  have well : Wf_rel_d ρ H := by
    rintro X xs ⟨u,ux⟩
    obtainₛ D,cut := ⟪a ∈ Y | ∃ v ∈ X, rd_entry0_sat_l(a,v,r)⟫
    obtain ⟨a,ay,au⟩ := onto u (xs u ux)
    obtain ⟨b,bd,min⟩ := wf D (fun c cd => cl.1 _ ((cut c).mp cd).1)
      ⟨a,(cut a).mpr ⟨ay,u,ux,au⟩⟩
    obtain ⟨_,v,vx,bv⟩ := (cut b).mp bd
    refine ⟨v,vx,?_⟩
    intro t tx tv
    obtain ⟨c,cy,ct⟩ := onto t (xs t tx)
    exact min c ((cut c).mpr ⟨cy,t,tx,ct⟩) ((edge ct bv).mp tv)
  have sm : GhSmallDiagram (M:=M) ρ S ρ H L B := by
    refine ⟨fun _ => id,?_,?_,?_,well⟩
    · intro t th
      obtain ⟨v,u,_,_,pr,bv,au,_⟩ := (ch t).mp th
      exact ⟨v,f.output_mem_of_pairMember bv,u,f.output_mem_of_pairMember au,pr⟩
    · intro u ul
      obtain ⟨_,_,au⟩ := (n u).mp ul
      exact f.output_mem_of_pairMember au
    intro t tb
    obtain ⟨u,s,a,pr,au,as'⟩ := (cb t).mp tb
    exact ⟨u,f.output_mem_of_pairMember au,s,labels a s (mem au) as',pr⟩
  have read {i u} (iu : Rd_entry_d i u Q) : M.mem i γ ∧ ∃ a, Rd_entry_d i a h ∧ Rd_entry_d a u r := by
    obtain ⟨t,pr,tq⟩ := iu
    obtain ⟨_,ig,_,a,pr',ia,au⟩ := (cq t).mp tq
    obtain ⟨rfl,rfl⟩ := J.injective pr pr'
    exact ⟨ig,a,ia,au⟩
  have put i (ig : M.mem i γ) : ∃ u, M.mem u ρ ∧ Rd_entry_d i u Q := by
    obtain ⟨a,ia⟩ := total i ig
    obtain ⟨u,ur,au⟩ := f.2.2 a (cl.2.1 i ig a ia)
    obtain ⟨t,pr⟩ := J.total i u
    exact ⟨u,ur,t,pr,(cq t).mpr ⟨i,ig,u,a,pr,ia,au⟩⟩
  have fq : M.IsSetFunctionFromTo J Q γ ρ := by
    refine ⟨⟨?_,?_⟩,?_,put⟩
    · intro t tq
      obtain ⟨i,_,u,_,pr,_⟩ := (cq t).mp tq
      exact ⟨i,u,pr⟩
    · intro i u v iu iv
      obtain ⟨_,a,ia,au⟩ := read iu
      obtain ⟨_,b,ib,bv⟩ := read iv
      obtain rfl := single i a b ia ib
      exact f.1.2 a u v au bv
    intro i
    exact ⟨fun ig => by obtain ⟨u,_,iu⟩ := put i ig; exact ⟨u,iu⟩,fun ⟨_,iu⟩ => (read iu).1⟩
  have agree x V W (ev : Bsem_d J T G N F x V) (ew : Bsem_d J ρ H L B x W)
      (a u) (au : Rd_entry_d a u r) : M.mem u W ↔ M.mem a V := by
    obtainₛ X,cut := ⟪v ∈ ρ | ∃ b, rd_entry0_sat_l(b,v,r) ∧ ¬(v ∈ W ↔ b ∈ V)⟫
    refine Classical.byContradiction fun ne => ?_
    obtain ⟨v,vx,min⟩ := well X (fun t tx => ((cut t).mp tx).1)
      ⟨u,(cut u).mpr ⟨f.output_mem_of_pairMember au,a,au,ne⟩⟩
    obtain ⟨vr,b,bv,bad⟩ := (cut v).mp vx
    have agree {c t} (ct : Rd_entry_d c t r) (tv : Rd_entry_d t v H) : M.mem t W ↔ M.mem c V :=
      Classical.byContradiction fun miss => min t ((cut t).mpr ⟨f.output_mem_of_pairMember ct,c,ct,miss⟩) tv
    have ex : (∃ t, M.mem t ρ ∧ Rd_entry_d t v H ∧ M.mem t W) ↔
        ∃ c, M.mem c T ∧ Rd_entry_d c b G ∧ M.mem c V := by
      constructor
      · rintro ⟨t,tr,tv,tw⟩
        obtain ⟨c,_,ct⟩ := onto t tr
        exact ⟨c,mem ct,(edge ct bv).mp tv,(agree ct tv).mp tw⟩
      rintro ⟨c,ct,bc,cv⟩
      obtain ⟨t,tr,tc⟩ := f.2.2 c (cl.2.2 b (f.input_mem_of_pairMember bv) c ct bc)
      have tv := (edge tc bv).mpr bc
      exact ⟨t,tr,tv,(agree tc tv).mpr cv⟩
    apply bad
    refine (bsem_node_l J ew vr).trans (Iff.trans ?_ (bsem_node_l J ev (mem bv)).symm)
    have lit : Blit_d J B x v ↔ Blit_d J F x b := exists_congr fun s => and_congr (leaf bv s) Iff.rfl
    have uni : Buni_d J L B v ↔ Buni_d J N F b :=
      and_congr (not_congr (neg bv)) (not_congr (exists_congr (leaf bv)))
    exact or_congr lit (or_congr (and_congr (neg bv) (not_congr ex)) (and_congr uni ex))
  refine ⟨sm,fq,?_⟩
  intro x i ig
  have hit j (jg : M.mem j γ) : GhBooleanRowHit Z ρ H L B Q x j ↔ GhBooleanRowHit Z T G N F h x j := by
    constructor
    · rintro ⟨W,ew,u,uw,ju⟩
      obtain ⟨_,a,ja,au⟩ := read ju
      obtain ⟨V,ev,_⟩ := bsem_exists_unique_l J Z wf N F x
      exact ⟨V,ev,a,(agree x V W ev ew a u au).mp uw,ja⟩
    rintro ⟨V,ev,a,av,ja⟩
    obtain ⟨u,_,au⟩ := f.2.2 a (cl.2.1 j jg a ja)
    obtain ⟨t,pr⟩ := J.total j u
    obtain ⟨W,ew,_⟩ := bsem_exists_unique_l J Z well L B x
    exact ⟨W,ew,u,(agree x V W ev ew a u au).mpr av,t,pr,(cq t).mpr ⟨j,jg,u,a,pr,ja,au⟩⟩
  exact and_congr (hit i ig) ⟨fun e j ji p => e j ji ((hit j (og.transitive i ig j ji)).mpr p),
    fun e j ji p => e j ji ((hit j (og.transitive i ig j ji)).mp p)⟩

#print axioms gh_st_order_diagram_unique
#print axioms gh_st_order_diagram_exists
#print axioms gh_st_order_diagram_sound
end UltimateL.Intro.RankMarker
