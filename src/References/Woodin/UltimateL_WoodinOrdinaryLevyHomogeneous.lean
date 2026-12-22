import UltimateL_LevyCollapse
import YesMetaZFC.Model.Forcing.Collapse.ProductTopTruth
import YesMetaZFC.SetTheory.Card.FiniteImage

/-! # Weak homogeneity of the ordinary Lévy collapse

This is the actual finite-partial-function presentation, not the padded
product of finite sequences. Two conditions determine an involution:
at a position where both are defined, transpose their two values.
Every moved condition keeps the same domain and the same ordinal value
bounds. Internal finiteness follows from a definable image of its graph.
-/
namespace UltimateL.Sealing
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

private set_predicate LevySwapPair_d / levySwapPair_m (p q a b) in M using Z.1 :=
  ⟪∃ i x y, kpair_sat_l(a,i,x) ∧ kpair_sat_l(b,i,y) ∧ fs_val_sat_l(p,q,i,x,y)⟫

variable {w δ K P U : M.Domain}

include Z in
private theorem levy_swap_value (L : Levy Z w δ K P U) {p q s i x : M.Domain}
    (hp : M.mem p P) (hq : M.mem q P) (hs : M.mem s P) (sx : Entry_d M i x s) :
    ∃ α n y, M.mem α δ ∧ M.mem n w ∧ KPair_d M i α n ∧ M.mem y α ∧ Fs_val_d p q i x y := by
  classical
  obtain ⟨α,aδ,n,nw,ip,xa⟩ := ((L.conditions s).mp hs).2 i x sx
  by_cases both : ∃ a b, Entry_d M i a p ∧ Entry_d M i b q
  · obtain ⟨a,b,ia,ib⟩ := both
    obtain ⟨α₁,_,n₁,_,ip₁,ma⟩ := ((L.conditions p).mp hp).2 i a ia
    obtain ⟨α₂,_,n₂,_,ip₂,mb⟩ := ((L.conditions q).mp hq).2 i b ib
    have aα : M.mem a α := (kpair_injective_l M ip₁ ip).1 ▸ ma
    have bα : M.mem b α := (kpair_injective_l M ip₂ ip).1 ▸ mb
    by_cases ea : x = a
    · exact ⟨α,n,b,aδ,nw,ip,bα,.inl ⟨a,b,ia,ib,.inl ⟨ea,rfl⟩⟩⟩
    by_cases eb : x = b
    · exact ⟨α,n,a,aδ,nw,ip,aα,.inl ⟨a,b,ia,ib,.inr (.inl ⟨eb,rfl⟩)⟩⟩
    · exact ⟨α,n,x,aδ,nw,ip,xa,.inl ⟨a,b,ia,ib,.inr (.inr ⟨ea,eb,rfl⟩)⟩⟩
  · exact ⟨α,n,x,aδ,nw,ip,xa,.inr ⟨both,rfl⟩⟩

include Z in
private theorem levy_swap_condition (L : Levy Z w δ K P U) (hw : M.IsOmega w) (oδ : M.IsOrdinal δ)
    {p q s : M.Domain} (hp : M.mem p P) (hq : M.mem q P) (hs : M.mem s P) :
    ∃ t, M.mem t P ∧ Fs_swap_d p q s t := by
  let f (u : M.Domain) (hu : M.mem u P) := ((L.conditions u).mp hu).1.1.1.2
  have funp := f p hp
  have funq := f q hq
  have funs := f s hs
  have fs := ((L.conditions s).mp hs).1
  obtainₛ B, bp := ⟪K × δ⟫ using I
  obtainₛ t, tb := ⟪b ∈ B | ∃ a ∈ s, LevySwapPair_d(p,q,a,b)⟫
  have graph b : M.mem b t ↔ ∃ a, M.mem a s ∧ LevySwapPair_d p q a b := by
    exact (tb b).trans ⟨And.right,fun ⟨a,as',i,x,y,pa,pb,h⟩ => by
      have ix : Entry_d M i x s := ⟨a,pa,as'⟩
      have ik := (fs.1.2 i x ix).1
      obtain ⟨α,n,y',ad,nw,pi,ya,h'⟩ := levy_swap_value Z L hp hq hs ix
      have hy := Fs_val_d.unique_l funp funq h' h
      exact ⟨(bp b).mpr ⟨i,ik,y,(hy ▸ (oδ.transitive α ad y' ya)),pb⟩,
        a,as',i,x,y,pa,pb,h⟩⟩
  have edge i y : Entry_d M i y t ↔ ∃ x, Entry_d M i x s ∧ Fs_val_d p q i x y := by
    constructor
    · rintro ⟨b,pb,bt⟩
      obtain ⟨a,as',j,x,z,pa,pb',h⟩ := (graph b).mp bt
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pb' pb
      exact ⟨x,⟨a,pa,as'⟩,h⟩
    · rintro ⟨x,⟨a,pa,as'⟩,h⟩
      obtain ⟨b,pb⟩ := I.total i y
      exact ⟨b,pb,(graph b).mpr ⟨a,as',i,x,y,pa,pb,h⟩⟩
  have rel : M.IsSetRelation I t := fun b bt => by
    obtain ⟨_,_,i,_,y,_,pb,_⟩ := (graph b).mp bt
    exact ⟨i,y,pb⟩
  have ft : Pfn_d I K δ t := by
    refine ⟨⟨rel,?_⟩,?_⟩
    · intro i y z iy iz
      obtain ⟨x,ix,h⟩ := (edge i y).mp iy
      obtain ⟨v,iv,h'⟩ := (edge i z).mp iz
      exact Fs_val_d.unique_l funp funq h (funs i x v ix iv ▸ h')
    · intro i y e
      obtain ⟨x,ix,h⟩ := (edge i y).mp e
      obtain ⟨α,n,y',ad,nw,pi,ya,h'⟩ := levy_swap_value Z L hp hq hs ix
      exact ⟨(fs.1.2 i x ix).1,Fs_val_d.unique_l funp funq h' h ▸ oδ.transitive α ad y' ya⟩
  let R : BinarySchema 2 := ⟨closedₛ levySwapPair_m (.bound 2) (.bound 3) (.bound 1) .newest⟩
  let ρ : Env M 2 := ⟨fun i => [p,q].get i,fun _ => s⟩
  have read a b : R.denote ρ a b ↔ LevySwapPair_d p q a b := by
    simp only [R,schema_read,levySwapPair_sat_l Z]
    rfl
  have fin : Finite_d I w t := ZF.finite_defined_image_l I Z hw fs.2 R ρ
    (fun a asa => by
      obtain ⟨i,x,pa⟩ := fs.1.1.1 a asa
      obtain ⟨_,_,y,_,_,_,_,h⟩ := levy_swap_value Z L hp hq hs ⟨a,pa,asa⟩
      obtain ⟨b,pb⟩ := I.total i y
      exact ⟨b,(read a b).mpr ⟨i,x,y,pa,pb,h⟩⟩)
    (fun a _ b c hb hc => by
      obtain ⟨i,x,y,pa,pb,ab⟩ := (read a b).mp hb
      obtain ⟨j,v,z,pa',pc,ac⟩ := (read a c).mp hc
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M pa' pa
      exact kpair_unique_l M Z.1 pb (Fs_val_d.unique_l funp funq ac ab ▸ pc))
    (fun b => (graph b).trans (exists_congr fun a => and_congr_right fun _ => (read a b).symm))
  have vals : LevyValues w δ t := by
    intro i y e
    obtain ⟨x,ix,h⟩ := (edge i y).mp e
    obtain ⟨α,n,y',ad,nw,pi,ya,h'⟩ := levy_swap_value Z L hp hq hs ix
    exact ⟨α,ad,n,nw,pi,Fs_val_d.unique_l funp funq h' h ▸ ya⟩
  exact ⟨t,(L.conditions t).mpr ⟨⟨ft,fin⟩,vals⟩,rel,edge⟩

include Z in
/-- For this actual collapse, any two conditions can be brought into
compatibility by an internal forcing automorphism. No generic has been
changed in this statement. -/
theorem Levy.weaklyHomogeneous (L : Levy Z w δ K P U) (hw : M.IsOmega w) (oδ : M.IsOrdinal δ) :
    Whom_d M P U P := by
  intro p q hp _ hq _
  let pick := fun s hs => levy_swap_condition Z L hw oδ hp hq (s:=s) hs
  have fn u (hu : M.mem u P) := ((L.conditions u).mp hu).1.1.1.2
  have rev {s t} (hs : M.mem s P) (st : Fs_swap_d p q s t) : Fs_swap_d p q t s := by
    refine ⟨((L.conditions s).mp hs).1.1.1.1,fun i y => ⟨?_,?_⟩⟩
    · intro iy
      obtain ⟨_,_,x,_,_,_,_,h⟩ := levy_swap_value Z L hp hq hs iy
      exact ⟨x,(st.2 i x).mpr ⟨y,iy,h⟩,h.symm_l⟩
    · rintro ⟨x,ix,xy⟩
      obtain ⟨v,iv,vx⟩ := (st.2 i x).mp ix
      exact Fs_val_d.unique_l (fn p hp) (fn q hq) vx.symm_l xy ▸ iv
  letₛ F := ⟪s ∈ P ↦ t ∈ P | Fs_swap_d(p,q,s,t)⟫ using I with ft, edge
  case unique => exact fun _ _ _ _ h k => h.unique_l Z.1 k
  case bound =>
    intro s t hs st
    obtain ⟨u,hu,su⟩ := pick s hs
    exact su.unique_l Z.1 st ▸ hu
  have sym {s t} (st : Entry_d M s t F) : Entry_d M t s F :=
    (edge t s).mpr ⟨ft.output_mem_of_pairMember st,rev (ft.input_mem_of_pairMember st) ((edge s t).mp st).2⟩
  have le {a b x y} (ax : Entry_d M a x F) (by' : Entry_d M b y F) (ab : Entry_d M a b U) :
      Entry_d M x y U :=
    (L.order x y).mpr ⟨ft.output_mem_of_pairMember ax,ft.output_mem_of_pairMember by',
      ((edge b y).mp by').2.mono_l ((edge a x).mp ax).2 ((L.order a b).mp ab).2.2 Z.1⟩
  have aut : Aut_d M P U P F := by
    refine aut_of_bij_l Z.1 (KP.exists_pair (ZF.modelsKP Z)) ⟨⟨ft,?_⟩,?_⟩
      (fun _ _ _ _ h k => ⟨le h k,le (sym h) (sym k)⟩) ?_
    · intro a b t at' bt
      exact ft.1.2 t a b (sym at') (sym bt)
    · intro t ht
      obtain ⟨s,hs,ts⟩ := pick t ht
      exact ⟨s,hs,sym ((edge t s).mpr ⟨ht,ts⟩)⟩
    · intro a b ax
      exact iff_of_false
        (fun e => KP.mem_irrefl_d (ZF.modelsKP Z) P (e ▸ ft.input_mem_of_pairMember ax))
        (fun e => KP.mem_irrefl_d (ZF.modelsKP Z) P (e ▸ ft.output_mem_of_pairMember ax))
  obtain ⟨s,hs,st⟩ := pick p hp
  have agree : Agree_d I s q := by
    intro i y z iy iz
    obtain ⟨x,ix,h⟩ := (st.2 i y).mp iy
    exact Fs_val_d.unique_l (fn p hp) (fn q hq) h (.inl ⟨x,z,ix,iz,.inl ⟨rfl,rfl⟩⟩)
  obtain ⟨R,fr,sr,qr⟩ := ZF.fn_union_l I Z hw ((L.conditions s).mp hs).1 ((L.conditions q).mp hq).1 agree
  obtainₛ r, union := ⟪s ∪ q⟫
  have sub : M.MemberSubset r R := fun x hx => ((union x).mp hx).elim (sr x) (qr x)
  have vr : LevyValues w δ r := by
    intro i y iy
    obtain ⟨a,p,ar⟩ := iy
    rcases (union a).mp ar with sat | qat
    · exact ((L.conditions s).mp hs).2 i y ⟨a,p,sat⟩
    · exact ((L.conditions q).mp hq).2 i y ⟨a,p,qat⟩
  have rp := (L.conditions r).mpr ⟨⟨pfn_subset_l I fr.1 sub,ZF.finite_subset_l I Z fr.2 sub⟩,vr⟩
  exact ⟨F,s,aut,(edge p s).mpr ⟨hp,st⟩,r,
    ⟨rp,fun e => KP.mem_irrefl_d (ZF.modelsKP Z) P (e ▸ rp),
      (L.order r s).mpr ⟨rp,hs,fun a ha => (union a).mpr (.inl ha)⟩⟩,
    (L.order r q).mpr ⟨rp,hq,fun a ha => (union a).mpr (.inr ha)⟩⟩

#print axioms Levy.weaklyHomogeneous
end UltimateL.Sealing
