import RouteAEnvelope
import YesMetaZFC.SetTheory.Pmax.Parameter.HCRealRelation
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition
import YesMetaZFC.SetTheory.Descriptive.Topology.Space
/- Exact copies of the indicated coding/separation/hull operations from
6c3c... HCNameForward, GHLimitRud, GHVoteLowRetract, GHClubWords and
the verified Item4 5c157e... GHLocalHullStep/GHLocalHullSetup.
Compiled in an isolated namespace; these are existing dependencies,
not new mathematical results. -/
namespace UltimateL.RouteA
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
include Z
/-- Actual Δ₀ separation in the plain relative Jensen limit. The
transitive parameter bound comes from earlier genuine levels. -/
theorem plain_jensen_limit_separation {β S B X : M.Domain} {n : Nat}
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (lev : Ja_d (M := M) S β B)
    (xB : M.mem X B) (φ : Delta0UnarySchema n) (ρ : Env M n)
    (params : ∀ i, M.mem (ρ.bound i) B) :
    ∃ Y, M.mem Y B ∧ ∀ x, M.mem x Y ↔ M.mem x X ∧ φ.toUnarySchema.denote ρ x := by
  let K := ZF.models_kpi_l Z
  let k := ZF.modelsKP Z
  have rud := plain_jensen_limit_rud Z lim lev
  have enclosure (y) (yB : M.mem y B) : ∃ U, M.mem U B ∧ M.TransitiveSet U ∧ M.mem y U := by
    obtain ⟨a,aβ,U,levU,yU⟩ := (ja_limit_l S K lim lev.2 y).mp yB
    exact ⟨U,ja_mem_l S K aβ levU lev.2,ja_transitive_l S K trS levU,yU⟩
  obtain ⟨U,uB,trU,xU⟩ := enclosure X xB
  obtain ⟨V,vB,trV,uv,all⟩ := rd_finite_enclosed_l k rud uB trU (List.ofFn ρ.bound) (by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact enclosure (ρ.bound i) (params i))
  exact rd_separation_l k rud (ja_transitive_l S K trS lev.2) vB trV φ ρ
    (fun i => all _ (List.mem_ofFn.mpr ⟨i,rfl⟩)) (uv X xU)


theorem gh_club_product (rc : Rd_closed_d C) (xc : M.mem X C) (yc : M.mem Y C) :
    ∃ V, M.mem V C ∧ M.IsCartesianProduct J V X Y := by
  obtain ⟨V,vc,read⟩ := rc.exists_l K .prod xc yc xc
  exact ⟨V,vc,fun p => (read p).trans
    ⟨fun ⟨x,y,hx,hy,h⟩ => ⟨x,hx,y,hy,h⟩,fun ⟨x,hx,y,hy,h⟩ => ⟨x,y,hx,hy,h⟩⟩⟩


set_predicate GhCodePair / ghCodePair_m (w f g x y c) in M :=
  ⟪Fn0_d(w,w,c) ∧ ∀ i ∈ w, ∀ a ∈ w, ∀ b ∈ w, ∀ z ∈ w,
    rd_entry0_sat_l(i,a,x) → rd_entry0_sat_l(i,b,y) → rd_entry0_sat_l(i,z,c) →
      (rd_entry0_sat_l(z,a,f) ∧ rd_entry0_sat_l(z,b,g))⟫



theorem gh_codePair_exists {ω f g x y : M.Domain} (hw : M.IsOmega ω)
    (idx : Kc_index_d J ω f g) (xf : Fn0_d ω ω x) (yf : Fn0_d ω ω y) :
    ∃ c, GhCodePair ω f g x y c := by
  let k := ZF.modelsKP Z
  let of := hw.isOrdinal k
  obtainₛ (point) c,fc,read := ⟪i ∈ ω ↦ v ∈ ω |
    ∃ a ∈ ω, ∃ b ∈ ω, rd_entry0_sat_l(i,a,x) ∧ rd_entry0_sat_l(i,b,y) ∧
      rd_entry0_sat_l(v,a,f) ∧ rd_entry0_sat_l(v,b,g)⟫ using J
  case value =>
    intro i iw
    obtain ⟨a,aw,ia⟩ := xf.2.1 i iw
    obtain ⟨b,bw,ib⟩ := yf.2.1 i iw
    obtain ⟨v,pair⟩ := oc_pair_exists_l J Z (of.mem aw) (of.mem bw)
    have vw := oc_pair_natural_l J Z hw aw bw pair
    have vf := (idx.read v a b).mpr ⟨aw,bw,pair⟩
    refine ⟨v,vw,⟨a,aw,b,bw,ia,ib,vf.1,vf.2⟩,?_⟩
    rintro z ⟨a',_,b',_,ia',ib',af,bg⟩
    have eqA := (fn0_function_l k xf).1.2 i a a' ia ia'
    have eqB := (fn0_function_l k yf).1.2 i b b' ib ib'
    exact oc_pair_unique_l J Z pair ((idx.read z a b).mp ⟨eqA.symm ▸ af,eqB.symm ▸ bg⟩).2.2
  refine ⟨c,fn0_of_function_l k fc,?_⟩
  intro i iw a aw b bw z zw ia ib iz
  obtain ⟨_,a',_,b',_,ia',ib',af,bg⟩ := (read i z).mp iz
  have eqA := (fn0_function_l k xf).1.2 i a' a ia' ia
  have eqB := (fn0_function_l k yf).1.2 i b' b ib' ib
  exact ⟨eqA ▸ af,eqB ▸ bg⟩

include Z in
theorem gh_codePair_inj {ω f g x y u v c : M.Domain}
    (idx : Kc_index_d J ω f g)
    (xf : Fn0_d ω ω x) (yf : Fn0_d ω ω y)
    (uf : Fn0_d ω ω u) (vf : Fn0_d ω ω v)
    (left : GhCodePair ω f g x y c) (right : GhCodePair ω f g u v c) :
    x = u ∧ y = v := by
  let k := ZF.modelsKP Z
  have digit i (iw : M.mem i ω) :
      (∃ a, Rd_entry_d i a x ∧ Rd_entry_d i a u) ∧
      (∃ b, Rd_entry_d i b y ∧ Rd_entry_d i b v) := by
    obtain ⟨a,aw,ia⟩ := xf.2.1 i iw
    obtain ⟨b,bw,ib⟩ := yf.2.1 i iw
    obtain ⟨a',aw',ia'⟩ := uf.2.1 i iw
    obtain ⟨b',bw',ib'⟩ := vf.2.1 i iw
    obtain ⟨z,zw,iz⟩ := left.1.2.1 i iw
    have l := left.2 i iw a aw b bw z zw ia ib iz
    have r := right.2 i iw a' aw' b' bw' z zw ia' ib' iz
    have eqA := (fn0_function_l k idx.fst).1.2 z a a' l.1 r.1
    have eqB := (fn0_function_l k idx.snd).1.2 z b b' l.2 r.2
    exact ⟨⟨a,ia,eqA.symm ▸ ia'⟩,⟨b,ib,eqB.symm ▸ ib'⟩⟩
  exact ⟨xf.ext_l Z.1 uf (fun i hi => (digit i hi).1),
    yf.ext_l Z.1 vf (fun i hi => (digit i hi).2)⟩


theorem gh_unpair_real {w f g c : M.Domain} (idx : Kc_index_d J w f g)
    (cf : Fn0_d w w c) : ∃ a b, Fn0_d w w a ∧ Fn0_d w w b ∧ GhCodePair w f g a b c := by
  obtain ⟨a,ca⟩ := cp0_exists_l (ZF.modelsKP Z) cf idx.fst
  obtain ⟨b,cb⟩ := cp0_exists_l (ZF.modelsKP Z) cf idx.snd
  exact ⟨a,b,ca.1,cb.1,cf,fun _ _ _ _ _ _ _ _ ia ib ic =>
    ⟨(ca.value_l cf idx.fst ic).mp ia,(cb.value_l cf idx.snd ic).mp ib⟩⟩


omit Z
private theorem ghHullCodePair_delta {n} (w f g x y c : Term n) :
    (ghCodePair_m w f g x y c).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _ (.forallMem _ (.forallMem _
    (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..) (.imp (rd_entry0_delta_l ..)
      (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))))))

set_predicate GhHullInstruction / ghHullInstruction_m (C z o S T Vt B F i b c y) in M :=
  ⟪(i = z ∧ rd_entry0_sat_l(b,y,F)) ∨
    (i = o ∧ ∃ x ∈ C, ∃ u ∈ C, rd_entry0_sat_l(b,x,F) ∧ rd_entry0_sat_l(c,u,F) ∧ kpair0_sat_l(y,x,u)) ∨
    ((i ≠ z ∧ i ≠ o) ∧
      ((∃ G ∈ Vt, ∃ a ∈ B, ∃ x ∈ C, rd_entry0_sat_l(i,G,T) ∧ rd_entry0_sat_l(b,x,F) ∧
        kpair0_sat_l(a,x,c) ∧ rd_entry0_sat_l(a,y,G)) ∨
        ((∀ G ∈ Vt, ¬ rd_entry0_sat_l(i,G,T)) ∧ y = S)))⟫

private theorem ghHullInstruction_delta {n} (C z o S T Vt B F i b c y : Term n) :
    (ghHullInstruction_m C z o S T Vt B F i b c y).IsDelta0 := by
  refine .disj (.conj (.atom ..) (rd_entry0_delta_l ..)) (.disj ?_ ?_)
  · exact .conj (.atom ..) (.existsMem _ (.existsMem _
      (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..) (kpair0_delta_l ..)))))
  · refine .conj (.conj (.neg (.atom ..)) (.neg (.atom ..))) (.disj ?_ ?_)
    · exact .existsMem _ (.existsMem _ (.existsMem _
        (.conj (rd_entry0_delta_l ..) (.conj (rd_entry0_delta_l ..)
          (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))))))
    · exact .conj (.forallMem _ (.neg (rd_entry0_delta_l ..))) (.atom ..)

set_predicate GhHullAct / ghHullAct_m (w R C f g z o S T Vt B F r y) in M :=
  ⟪∃ t ∈ R, ∃ h ∈ R, ∃ b ∈ R, ∃ c ∈ R, ∃ i ∈ w,
    GhCodePair(w,f,g,t,h,r) ∧ GhCodePair(w,f,g,b,c,h) ∧ rd_entry0_sat_l(z,i,t) ∧
    GhHullInstruction(C,z,o,S,T,Vt,B,F,i,b,c,y)⟫

/-- The equality-normalized mathematical form of a decoded instruction. -/
def GhHullResult (C z o S T Vt B F i b c y : M.Domain) : Prop :=
  (i = z ∧ Rd_entry_d b y F) ∨
    (i = o ∧ ∃ x, M.mem x C ∧ ∃ u, M.mem u C ∧
      Rd_entry_d b x F ∧ Rd_entry_d c u F ∧ KPair_d M y x u) ∨
    ((i ≠ z ∧ i ≠ o) ∧
      ((∃ G, M.mem G Vt ∧ ∃ a, M.mem a B ∧ ∃ x, M.mem x C ∧
        Rd_entry_d i G T ∧ Rd_entry_d b x F ∧ KPair_d M a x c ∧ Rd_entry_d a y G) ∨
        ((∀ G, M.mem G Vt → ¬ Rd_entry_d i G T) ∧ y = S)))

include Z in
theorem gh_hull_instruction_iff (C z o S T Vt B F i b c y : M.Domain) :
    GhHullInstruction C z o S T Vt B F i b c y ↔ GhHullResult C z o S T Vt B F i b c y := by
  have ee (a b : M.Domain) : (∀ v, M.mem v a ↔ M.mem v b) ↔ a = b :=
    ⟨Z.1.eq_of_same_members a b,fun e => e ▸ fun _ => Iff.rfl⟩
  simp only [GhHullInstruction,GhHullResult,ee]

include Z in
theorem gh_hull_act_iff (w R C f g z o S T Vt B F r y : M.Domain) :
    GhHullAct w R C f g z o S T Vt B F r y ↔
      ∃ t, M.mem t R ∧ ∃ h, M.mem h R ∧ ∃ b, M.mem b R ∧ ∃ c, M.mem c R ∧ ∃ i, M.mem i w ∧
        GhCodePair w f g t h r ∧ GhCodePair w f g b c h ∧ Rd_entry_d z i t ∧
        ((i = z ∧ Rd_entry_d b y F) ∨
          (i = o ∧ ∃ x, M.mem x C ∧ ∃ u, M.mem u C ∧
            Rd_entry_d b x F ∧ Rd_entry_d c u F ∧ KPair_d M y x u) ∨
          ((i ≠ z ∧ i ≠ o) ∧
            ((∃ G, M.mem G Vt ∧ ∃ a, M.mem a B ∧ ∃ x, M.mem x C ∧
              Rd_entry_d i G T ∧ Rd_entry_d b x F ∧ KPair_d M a x c ∧ Rd_entry_d a y G) ∨
              ((∀ G, M.mem G Vt → ¬ Rd_entry_d i G T) ∧ y = S)))) := by
  simp only [GhHullAct,gh_hull_instruction_iff Z,GhHullResult]

theorem gh_hull_act_delta {n} (w R C f g z o S T Vt B F r y : Term n) :
    (ghHullAct_m w R C f g z o S T Vt B F r y).IsDelta0 :=
  .existsMem _ (.existsMem _ (.existsMem _ (.existsMem _ (.existsMem _
    (.conj (ghHullCodePair_delta ..) (.conj (ghHullCodePair_delta ..)
      (.conj (rd_entry0_delta_l ..) (ghHullInstruction_delta ..))))))))

private set_predicate GhHullTransition / ghHullTransition_m (w R C f g z o S T Vt B F G) in M :=
  ⟪Fn0_d(R,C,G) ∧ ∀ r ∈ R, ∀ y ∈ C, rd_entry0_sat_l(r,y,G) ↔
    GhHullAct(w,R,C,f,g,z,o,S,T,Vt,B,F,r,y)⟫

private theorem ghHullTransition_delta {n} (w R C f g z o S T Vt B F G : Term n) :
    (ghHullTransition_m w R C f g z o S T Vt B F G).IsDelta0 :=
  .conj (fn0_delta_l ..) (.forallMem _ (.forallMem _
    (.iff (rd_entry0_delta_l ..) (gh_hull_act_delta ..))))

def gh_hull_step_params (w R C f g z o S T Vt B : M.Domain) : Fin 11 → M.Domain :=
  fun i => [w,R,C,f,g,z,o,S,T,Vt,B].get i

/-- A single Δ₀ schema for one transition of the real-chart hull run. -/
noncomputable def GhHullStep : Delta0BinarySchema 11 where
  code := closedₛ ghHullTransition_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
    (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 1) .newest
  delta0 := deltaₛ ghHullTransition_delta ..

include Z in
theorem gh_hull_step_denote (w R C f g z o S T Vt B F F' : M.Domain) (u : Nat → M.Domain) :
    GhHullStep.toBinarySchema.denote ⟨gh_hull_step_params w R C f g z o S T Vt B,u⟩ F F' ↔
      Fn0_d R C F' ∧ ∀ r, M.mem r R → ∀ y, M.mem y C →
        (Rd_entry_d r y F' ↔ GhHullAct w R C f g z o S T Vt B F r y) := by
  simp only [schema_eval,GhHullStep,ghHullTransition_sat_l Z.1]
  rfl

#print axioms gh_hull_step_denote

variable {w R C f g z o S T Vt B F : M.Domain}

include Z in
private theorem gh_hull_instruction_value
    (zo : z ≠ o) (sc : M.mem S C)
    (pairC : ∀ x, M.mem x C → ∀ x', M.mem x' C → ∃ y, M.mem y C ∧ KPair_d M y x x')
    (tf : M.IsSetFunction J T)
    (response : ∀ i G, Rd_entry_d i G T → M.IsSetFunctionFromTo J G B C)
    (vr : ∀ G, M.mem G Vt ↔ ∃ i, Rd_entry_d i G T)
    (pairs : M.IsCartesianProduct J B C R)
    (ff : M.IsSetFunctionFromTo J F R C) (i b c : M.Domain) (br : M.mem b R) (cr : M.mem c R) :
    ∃ y, M.mem y C ∧ GhHullResult C z o S T Vt B F i b c y ∧
      ∀ y', GhHullResult C z o S T Vt B F i b c y' → y = y' := by
  obtain ⟨x,xc,bx⟩ := ff.2.2 b br
  by_cases iz : i = z
  · refine ⟨x,xc,.inl ⟨iz,bx⟩,?_⟩
    intro y hy
    rcases hy with ⟨_,by'⟩ | ⟨io,_⟩ | ⟨⟨nz,_⟩,_⟩
    · exact ff.1.2 b x y bx by'
    · exact (zo (iz.symm.trans io)).elim
    · exact (nz iz).elim
  by_cases io : i = o
  · obtain ⟨v,vc,cv⟩ := ff.2.2 c cr
    obtain ⟨y,yc,p⟩ := pairC x xc v vc
    refine ⟨y,yc,.inr (.inl ⟨io,x,xc,v,vc,bx,cv,p⟩),?_⟩
    intro y' hy
    rcases hy with ⟨ez,_⟩ | ⟨_,x',_,v',_,bx',cv',p'⟩ | ⟨⟨_,no⟩,_⟩
    · exact (iz ez).elim
    · obtain rfl := ff.1.2 b x x' bx bx'
      obtain rfl := ff.1.2 c v v' cv cv'
      exact kpair_unique_l M Z.1 p p'
    · exact (no io).elim
  by_cases found : ∃ G, Rd_entry_d i G T
  · obtain ⟨G,iG⟩ := found
    have gV := (vr G).mpr ⟨i,iG⟩
    have gf := response i G iG
    obtain ⟨a,pa⟩ := J.total x c
    have aB := (pairs a).mpr ⟨x,xc,c,cr,pa⟩
    obtain ⟨y,yc,ay⟩ := gf.2.2 a aB
    refine ⟨y,yc,.inr (.inr ⟨⟨iz,io⟩,.inl ⟨G,gV,a,aB,x,xc,iG,bx,pa,ay⟩⟩),?_⟩
    intro y' hy
    rcases hy with ⟨ez,_⟩ | ⟨eo,_⟩ | ⟨_,⟨G',_,a',_,x',_,iG',bx',pa',ay'⟩ | ⟨absent,_⟩⟩
    · exact (iz ez).elim
    · exact (io eo).elim
    · obtain rfl := tf.2 i G G' iG iG'
      obtain rfl := ff.1.2 b x x' bx bx'
      obtain rfl := kpair_unique_l M Z.1 pa pa'
      exact gf.1.2 a y y' ay ay'
    · exact (absent G gV iG).elim
  · have absent : ∀ G, M.mem G Vt → ¬ Rd_entry_d i G T := fun G _ iG => found ⟨G,iG⟩
    refine ⟨S,sc,.inr (.inr ⟨⟨iz,io⟩,.inr ⟨absent,rfl⟩⟩),?_⟩
    intro y hy
    rcases hy with ⟨ez,_⟩ | ⟨eo,_⟩ | ⟨_,⟨G,_,_,_,_,_,iG,_,_,_⟩ | ⟨_,e⟩⟩
    · exact (iz ez).elim
    · exact (io eo).elim
    · exact (found ⟨G,iG⟩).elim
    · exact e.symm

include Z in
private theorem gh_hull_act_value (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (zw : M.mem z w) (zo : z ≠ o) (sc : M.mem S C)
    (pairC : ∀ x, M.mem x C → ∀ x', M.mem x' C → ∃ y, M.mem y C ∧ KPair_d M y x x')
    (tf : M.IsSetFunction J T)
    (response : ∀ i G, Rd_entry_d i G T → M.IsSetFunctionFromTo J G B C)
    (vr : ∀ G, M.mem G Vt ↔ ∃ i, Rd_entry_d i G T)
    (pairs : M.IsCartesianProduct J B C R)
    (ff : M.IsSetFunctionFromTo J F R C) (r : M.Domain) (rr : M.mem r R) :
    ∃ y, M.mem y C ∧ GhHullAct w R C f g z o S T Vt B F r y ∧
      ∀ y', GhHullAct w R C f g z o S T Vt B F r y' → y = y' := by
  have rf a (ar : M.mem a R) := fn0_of_function_l K ((real.2 a).mp ar)
  have fr a (af : Fn0_d w w a) := (real.2 a).mpr (fn0_function_l K af)
  obtain ⟨t,h,tfn,ah,ph⟩ := gh_unpair_real Z idx (rf r rr)
  obtain ⟨b,c,ab,ac,pc⟩ := gh_unpair_real Z idx ah
  obtain ⟨i,iw,zi⟩  := tfn.2.1 z zw
  obtain ⟨y,yc,res,unique⟩ :=
    gh_hull_instruction_value Z zo sc pairC tf response vr pairs ff i b c (fr b ab) (fr c ac)
  refine ⟨y,yc,(gh_hull_act_iff Z ..).mpr
    ⟨t,fr t tfn,h,fr h ah,b,fr b ab,c,fr c ac,i,iw,ph,pc,zi,res⟩,?_⟩
  intro y' act
  obtain ⟨t',tr',h',hr',b',br',c',cr',i',_,ph',pc',zi',res'⟩ :=
    (gh_hull_act_iff Z ..).mp act
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx tfn ah (rf t' tr') (rf h' hr') ph ph'
  obtain ⟨rfl,rfl⟩ := gh_codePair_inj Z idx ab ac (rf b' br') (rf c' cr') pc pc'
  obtain rfl := (fn0_function_l K tfn).1.2 z i i' zi zi'
  exact unique y' res'

private set_predicate GhHullGraphRow / ghHullGraphRow_m (w R C f g z o S T Vt B F p) in M :=
  ⟪∃ r ∈ R, ∃ y ∈ C, kpair0_sat_l(p,r,y) ∧ GhHullAct(w,R,C,f,g,z,o,S,T,Vt,B,F,r,y)⟫

private theorem ghHullGraphRow_delta {n} (w R C f g z o S T Vt B F p : Term n) :
    (ghHullGraphRow_m w R C f g z o S T Vt B F p).IsDelta0 :=
  .existsMem _ (.existsMem _ (.conj (kpair0_delta_l ..) (gh_hull_act_delta ..)))

include Z in
set_option maxHeartbeats 2000000 in
/-- Each real chart has exactly one next chart. If the current chart
and the fixed dispatch parameters are in the true Jensen limit, that
same next chart lies there by bounded separation on its real product. -/
theorem gh_local_hull_step {β X W : M.Domain} (u : Nat → M.Domain)
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (zw : M.mem z w) (zo : z ≠ o) (sc : M.mem S C)
    (pairC : ∀ x, M.mem x C → ∀ x', M.mem x' C → ∃ y, M.mem y C ∧ KPair_d M y x x')
    (tf : M.IsSetFunction J T)
    (response : ∀ i G, Rd_entry_d i G T → M.IsSetFunctionFromTo J G B C)
    (vr : ∀ G, M.mem G Vt ↔ ∃ i, Rd_entry_d i G T)
    (pairs : M.IsCartesianProduct J B C R)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet W) (up : Ja_d W β X)
    (vX : ∀ i, M.mem (gh_hull_step_params w R C f g z o S T Vt B i) X) :
    ∀ F, M.IsSetFunctionFromTo J F R C →
      ∃ G, M.IsSetFunctionFromTo J G R C ∧
        GhHullStep.toBinarySchema.denote ⟨gh_hull_step_params w R C f g z o S T Vt B,u⟩ F G ∧
        (∀ G', GhHullStep.toBinarySchema.denote ⟨gh_hull_step_params w R C f g z o S T Vt B,u⟩ F G' →
          G = G') ∧ (M.mem F X → M.mem G X) := by
  intro F ff
  obtainₛ (point) G,gF,rows := ⟪r ∈ R ↦ y ∈ C | GhHullAct(w,R,C,f,g,z,o,S,T,Vt,B,F,r,y)⟫ using J
  case value =>
    exact gh_hull_act_value Z real idx zw zo sc pairC tf response vr pairs ff
  have read := gh_hull_step_denote Z w R C f g z o S T Vt B F
  refine ⟨G,gF,(read G u).mpr ⟨fn0_of_function_l K gF,?_⟩,?_,?_⟩
  · intro r rr y _
    exact ⟨fun yes => ((rows r y).mp yes).2,fun act => (rows r y).mpr ⟨rr,act⟩⟩
  · intro G' step
    obtain ⟨gF',rule⟩ := (read G' u).mp step
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pg
      obtain ⟨r,y,hp⟩ := gF.1.1 p pg
      have edge : Rd_entry_d r y G := ⟨p,hp,pg⟩
      obtain ⟨rr,act⟩ := (rows r y).mp edge
      obtain ⟨q,hq,qg⟩ := (rule r rr y (gF.output_mem_of_pairMember edge)).mpr act
      exact kpair_unique_l M Z.1 hq hp ▸ qg
    · intro pg
      obtain ⟨r,y,hp⟩ := (fn0_function_l K gF').1.1 p pg
      have rr := (gF'.bound_l ⟨p,hp,pg⟩).1
      have yc := (gF'.bound_l ⟨p,hp,pg⟩).2
      have act := (rule r rr y yc).mp ⟨p,hp,pg⟩
      obtain ⟨q,hq,qg⟩ := (rows r y).mpr ⟨rr,act⟩
      exact kpair_unique_l M Z.1 hq hp ▸ qg
  · intro fX
    have rX : M.mem R X := vX 1
    have cX : M.mem C X := vX 2
    obtain ⟨P,pX,box⟩ := gh_club_product Z (plain_jensen_limit_rud Z lim up) rX cX
    let φ : Delta0UnarySchema 12 := {
      code := closedₛ ghHullGraphRow_m (.bound 2) (.bound 3) (.bound 4) (.bound 5)
        (.bound 6) (.bound 7) (.bound 8) (.bound 9) (.bound 10) (.bound 11) (.bound 12) (.bound 1) .newest
      delta0 := deltaₛ ghHullGraphRow_delta .. }
    let ρ : Env M 12 := ⟨Fin.cases F (gh_hull_step_params w R C f g z o S T Vt B),u⟩
    obtain ⟨D,dX,filter⟩ := plain_jensen_limit_separation Z lim trS up pX φ ρ (Fin.cases fX vX)
    have spec p : M.mem p D ↔ M.mem p P ∧ GhHullGraphRow w R C f g z o S T Vt B F p := by
      rw [filter]
      simp only [schema_read,φ,ghHullGraphRow_sat_l Z.1]
      rfl
    suffices e : D = G by exact e ▸ dX
    apply Z.1.eq_of_same_members
    intro p
    constructor
    · intro pd
      obtain ⟨_,r,rr,y,_,hp,act⟩ := (spec p).mp pd
      obtain ⟨q,hq,qg⟩ := (rows r y).mpr ⟨rr,act⟩
      exact kpair_unique_l M Z.1 hq hp ▸ qg
    · intro pg
      obtain ⟨r,y,hp⟩ := gF.1.1 p pg
      have edge : Rd_entry_d r y G := ⟨p,hp,pg⟩
      obtain ⟨rr,act⟩ := (rows r y).mp edge
      have yc := gF.output_mem_of_pairMember edge
      exact (spec p).mpr ⟨(box p).mpr ⟨r,rr,y,yc,hp⟩,r,rr,y,yc,hp,act⟩

#print axioms gh_hull_act_iff
#print axioms gh_hull_act_delta
#print axioms gh_local_hull_step

include Z in
theorem gh_local_hull_instruction {w R f g z i a b : M.Domain}
    (real : Baire_d J w R) (idx : Kc_index_d J w f g)
    (zw : M.mem z w) (iw : M.mem i w) (ar : M.mem a R) (br : M.mem b R) :
    ∃ t h r, M.mem t R ∧ M.mem h R ∧ M.mem r R ∧
      GhCodePair w f g t h r ∧ GhCodePair w f g a b h ∧ Rd_entry_d z i t := by
  obtain ⟨t,tf,read⟩ := ZF.exists_constantFunction Z J (source := w) iw
  have rf u (ur : M.mem u R) := fn0_of_function_l K ((real.2 u).mp ur)
  have fr u (uf : Fn0_d w w u) := (real.2 u).mpr (fn0_function_l K uf)
  obtain ⟨h,p⟩ := gh_codePair_exists Z real.1 idx (rf a ar) (rf b br)
  obtain ⟨r,q⟩ := gh_codePair_exists Z real.1 idx (fn0_of_function_l K tf) p.1
  exact ⟨t,h,r,(real.2 t).mpr tf,fr h p.1,fr r q.1,q,p,(read z i).mpr ⟨zw,rfl⟩⟩


end UltimateL.RouteA
