import UltimateL_Intro_ResponsePlay

/-! # Patching local decisions on arbitrary topological spaces

The source need not be Baire. A maximal disjoint family of open sets
with local decisions gives a dense open union. At each internal index
take the union of the corresponding local dense opens inside the pieces.
-/
namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u

variable {M : Structure.{u}} {w R A X T f L H : M.Domain}

set_predicate Preimage / preimage_m (R A f x) in M :=
  ⟪∃ y ∈ R, rd_entry0_sat_l(x,y,f) ∧ y ∈ A⟫

set_predicate Positive / positive_m (w R A T f V F) in M :=
  ⟪∀ x ∈ V, ResidualPoint(w,T,F,x) → Preimage(R,A,f,x)⟫

set_predicate UniformPiece / uniformPiece_m (w R A T f V F) in M :=
  ⟪DenseSequence(w,T,F) ∧ (Positive(w,R,A,T,f,V,F) ∨
    ∀ x ∈ V, ResidualPoint(w,T,F,x) → ¬ Preimage(R,A,f,x))⟫

def LocallyDecided (w R A X T f : M.Domain) : Prop :=
  ∀ U, M.mem U T → (∃ x, M.mem x U) → ∃ V F, M.mem V T ∧
    (∃ y, M.mem y V) ∧ M.MemberSubset V U ∧ M.MemberSubset V X ∧
    UniformPiece (M := M) w R A T f V F

set_predicate Patched / patched_m (L H n x) in M :=
  ⟪∃ V ∈ L, x ∈ V ∧ ∃ F D, rd_entry0_sat_l(V,F,H) ∧ rd_entry0_sat_l(n,D,F) ∧ x ∈ D⟫

structure Pieces (w R A T f L H : M.Domain) : Prop where
  opened : M.MemberSubset L T
  disjoint : ∀ V, M.mem V L → ∀ W, M.mem W L → ∀ x, M.mem x V → M.mem x W → V = W
  dense : ∀ U, M.mem U T → ∀ x, M.mem x U → ∃ y, M.mem y U ∧ ∃ V, M.mem V L ∧ M.mem y V
  values : ∀ V, M.mem V L → ∃ F, Rd_entry_d (M := M) V F H ∧ UniformPiece (M := M) w R A T f V F
  single : ∀ V F G, Rd_entry_d (M := M) V F H → Rd_entry_d (M := M) V G H → F = G

variable (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => pairs C

include C in
theorem pieces_exist (top : Topology (M := M) X T)
    (locality : LocallyDecided (M := M) w R A X T f) :
    ∃ L H, Pieces (M := M) w R A T f L H := by
  obtain ⟨P,U,o⟩ := open_poset Z top
  obtainₛ B,read := ⟪V ∈ P | ∃ F, UniformPiece(w,R,A,T,f,V,F)⟫
  obtain ⟨L,sub,ant,maximal⟩ := antichain_subset_l C (o.cond Z) B
  obtain ⟨W,prod⟩ := ZF.exists_cartesianProduct Z I w T
  obtain ⟨Q,pow⟩ := ZF.exists_powerSet Z W
  let ρ : Env M 5 := ⟨fun n => [w,R,A,T,f].get n,fun _ => w⟩
  let φ : BinarySchema 5 := {code := closedₛ
    (uniformPiece_m (.bound 2) (.bound 3) (.bound 4) (.bound 5) (.bound 6) (.bound 1) .newest)}
  have sat v F : φ.denote ρ v F ↔ UniformPiece (M := M) w R A T f v F :=
    uniformPiece_sat_l Z.1 ((ρ.push v).push F) (.bound 2) (.bound 3) (.bound 4) (.bound 5)
      (.bound 6) (.bound 1) .newest
  obtain ⟨H,fn,law⟩ := ZFC.uniformize_formula_l I C φ ρ (X := L) (Y := Q) (by
    intro V hv
    obtain ⟨_,F,ok⟩ := (read V).mp (sub V hv)
    exact ⟨F,(pow F).mpr (fun x hx => (prod x).mpr (ok.1.1.1 x hx)),(sat _ _).mpr ok⟩)
  refine ⟨L,H,fun v hv => ((o.carrier v).mp (ant.1 v hv).1).1,?_,?_,?_,fn.1.2⟩
  · intro v hv t ht x xv xt
    obtain ⟨r,hr,_,rv,rt⟩ := o.common (ant.1 v hv).1 (ant.1 t ht).1 xv xt
    exact ant.2 v t hv ht ⟨r,⟨hr,fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ hr),rv⟩,rt⟩
  · intro W hW x hx
    obtain ⟨V,F,hV,ne,le,_,ok⟩ := locality W hW ⟨x,hx⟩
    have vp := (o.carrier _).mpr ⟨hV,ne⟩
    obtain ⟨t,ht,r,hr,rt⟩ := maximal V ((read V).mpr ⟨vp,F,ok⟩) vp
      (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ vp))
    obtain ⟨y,hy⟩ := ((o.carrier r).mp hr.1).2
    exact ⟨y,le _ (((o.order r V).mp hr.2.2).2.2 _ hy),t,ht,((o.order r t).mp rt).2.2 _ hy⟩
  · intro V hv
    obtain ⟨F,_,vf⟩ := fn.2.2 V hv
    exact ⟨F,vf,(sat V F).mp (law V F vf)⟩


section Patch
variable (top : Topology (M := M) X T) (pieces : Pieces (M := M) w R A T f L H)
include C top pieces

theorem patched_open (n : M.Domain) :
    ∃ D, M.mem D T ∧ ∀ x, M.mem x D ↔ Patched (M := M) L H n x := by
  obtainₛ B,read := ⟪O ∈ T | ∃ V ∈ L, ∃ F U, rd_entry0_sat_l(V,F,H) ∧
    rd_entry0_sat_l(n,U,F) ∧ ∀ x ∈ X, x ∈ O ↔ x ∈ V ∧ x ∈ U⟫
  obtain ⟨D,hd,un⟩ := top.2 B (fun _ h => ((read _).mp h).1)
  refine ⟨D,hd,?_⟩
  intro x
  constructor
  · intro hx
    have xx := top.1.2.1 D hd x hx
    obtain ⟨O,ho,xo⟩ := (un x xx).mp hx
    obtain ⟨_,V,hv,F,U,vf,nu,inter⟩ := (read O).mp ho
    obtain ⟨xv,xu⟩ := (inter x xx).mp xo
    exact ⟨V,hv,xv,F,U,vf,nu,xu⟩
  · rintro ⟨V,hv,xv,F,U,vf,nu,xu⟩
    obtain ⟨F',vf',ok⟩ := pieces.values V hv
    obtain rfl := pieces.single V F F' vf vf'
    have vu := pieces.opened V hv
    have hu := (ok.1.1.bound_l nu).2
    obtain ⟨O,ho,inter⟩ := top.1.2.2 V vu U hu
    have xx := top.1.2.1 V vu x xv
    exact (un x xx).mpr ⟨O,(read O).mpr ⟨ho,V,hv,F,U,vf,nu,inter⟩,
      (inter x xx).mpr ⟨xv,xu⟩⟩

theorem patched_sequence :
    ∃ G, DenseSequence (M := M) w T G ∧
    ∀ x, ResidualPoint (M := M) w T G x → ∀ n, M.mem n w → Patched (M := M) L H n x := by
  obtainₛ G,fn,law := ⟪n ∈ w ↦ D ∈ T | D ∈ T ∧ ∀ x, x ∈ D ↔ Patched(L,H,n,x)⟫ using I
  case total => exact fun n _ => patched_open C top pieces n
  case unique => exact fun _ _ _ _ h k => Z.1.eq_of_same_members _ _ fun x => (h.2 x).trans (k.2 x).symm
  refine ⟨G,⟨fn0_of_function_l (ZF.modelsKP Z) fn,?_⟩,?_⟩
  · intro n hn D _ nd U hu x hx
    obtain ⟨y,yu,V,hv,yv⟩ := pieces.dense U hu x hx
    obtain ⟨F,vf,ok⟩ := pieces.values V hv
    obtain ⟨A,ha,na⟩ := ok.1.1.2.1 n hn
    obtain ⟨O,ho,inter⟩ := top.1.2.2 U hu V (pieces.opened V hv)
    obtain ⟨z,hz,za⟩ := ok.1.2 n hn A ha na O ho y ((inter y (top.1.2.1 U hu y yu)).mpr ⟨yu,yv⟩)
    obtain ⟨zu,zv⟩ := (inter z (top.1.2.1 O ho z hz)).mp hz
    exact ⟨z,zu,(((law n D).mp nd).2.2 z).mpr ⟨V,hv,zv,F,A,vf,na,za⟩⟩
  · intro x res n hn
    obtain ⟨D,hd,nd⟩ := fn.2.2 n hn
    exact (((law n D).mp nd).2.2 x).mp (res n hn D hd nd)

theorem Pieces.certificate (hw : M.IsOmega w) :
    ∃ G, BaireCertificate (M := M) w R A X T f G := by
  obtain ⟨G,dense,hit⟩ := patched_sequence C top pieces
  obtainₛ B,read := ⟪V ∈ L | ∃ F, rd_entry0_sat_l(V,F,H) ∧ Positive(w,R,A,T,f,V,F)⟫
  obtain ⟨U,hu,un⟩ := top.2 B (fun _ h => pieces.opened _ ((read _).mp h).1)
  refine ⟨G,dense,U,hu,?_⟩
  intro x hx res
  obtain ⟨z,_,hz⟩ := hw.1.1
  obtain ⟨V,hv,xv,_⟩ := hit x res z hz
  obtain ⟨F,vf,ok⟩ := pieces.values V hv
  have onV : ResidualPoint (M := M) w T F x := by
    intro n hn D _ nd
    obtain ⟨W,hq,xq,F',D',qf,nd',xd⟩ := hit x res n hn
    obtain rfl := pieces.disjoint V hv W hq x xv xq
    obtain rfl := pieces.single _ _ _ vf qf
    obtain rfl := (fn0_function_l (ZF.modelsKP Z) ok.1.1).1.2 _ _ _ nd nd'
    exact xd
  constructor
  · intro xu
    obtain ⟨W,hw',xw⟩ := (un x hx).mp xu
    obtain ⟨hl,F',wf,yes⟩ := (read W).mp hw'
    obtain rfl := pieces.disjoint V hv W hl x xv xw
    obtain rfl := pieces.single _ _ _ vf wf
    exact yes x xv onV
  · intro yes
    exact (un x hx).mpr ⟨V,(read V).mpr ⟨hv,F,vf,
      ok.2.resolve_right fun no => no x xv onV yes⟩,xv⟩

end Patch

include C in
theorem local_certificate (hw : M.IsOmega w) (top : Topology (M := M) X T)
    (locality : LocallyDecided (M := M) w R A X T f) :
    ∃ G, BaireCertificate (M := M) w R A X T f G := by
  obtain ⟨_,_,h⟩ := pieces_exist C top locality
  exact Pieces.certificate C top h hw

end UltimateL.Intro.WeakCollapse
