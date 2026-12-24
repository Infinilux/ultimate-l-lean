import UltimateL_WoodinGHLarsonRunCode

/-! Equality of occurrence codes preserves the actual sound payoff.
The quotient need not be constructed in order to transport a filter:
the link between occurrences gives its actual image by Separation. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def GhLarsonRunLink (y z a b : M.Domain) : Prop :=
  ∃ i, Rd_entry_d i a y ∧ Rd_entry_d i b z

structure GhLarsonLinkedRuns (w P L B τ y z : M.Domain) : Prop where
  same : ∀ {a b c d}, GhLarsonRunLink y z a c → GhLarsonRunLink y z b d → (a=b ↔ c=d)
  condition : ∀ {a c}, GhLarsonRunLink y z a c → (M.mem a P ↔ M.mem c P)
  index : ∀ {a c}, GhLarsonRunLink y z a c → ((∃ D, Rd_entry_d a D B) ↔ ∃ D, Rd_entry_d c D B)
  order : ∀ {a b c d}, GhLarsonRunLink y z a c → GhLarsonRunLink y z b d →
    (Rd_entry_d a b L ↔ Rd_entry_d c d L)
  dense : ∀ {a b c d}, GhLarsonRunLink y z a c → GhLarsonRunLink y z b d →
    ((∃ D, Rd_entry_d a D B ∧ M.mem b D) ↔ ∃ D, Rd_entry_d c D B ∧ M.mem d D)
  named : ∀ {a c i j}, GhLarsonRunLink y z a c → M.mem i w → M.mem j w →
    (GhLarsonNamePair τ a i j ↔ GhLarsonNamePair τ c i j)

include Z in
private theorem larson_finite_tags {w : M.Domain} (hw : M.IsOmega w) (n : Nat) :
    ∃ f : Fin n → M.Domain, (∀ i, M.mem (f i) w) ∧ Function.Injective f ∧
      ∃ b, M.mem b w ∧ ∀ i, M.mem (f i) b := by
  induction n with
  | zero =>
    obtain ⟨b,_,bw⟩ := hw.1.1
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun {i} => Fin.elim0 i,b,bw,fun i => Fin.elim0 i⟩
  | succ n ih =>
    obtain ⟨g,gw,gi,b,bw,gb⟩ := ih
    obtain ⟨c,suc,cw⟩ := hw.1.2 b bw
    let f : Fin (n+1) → M.Domain := Fin.cases b g
    refine ⟨f,?_,?_,c,cw,?_⟩
    · intro i
      exact Fin.cases (motive := fun i => M.mem (f i) w)
        (by simpa [f] using bw) (fun j => by simpa [f] using gw j) i
    · have uniq : ∀ i j, f i = f j → i=j := by
        intro i
        refine Fin.cases (motive := fun i => ∀ j, f i = f j → i=j) ?_ ?_ i
        · intro j
          refine Fin.cases (motive := fun j => f 0 = f j → (0 : Fin (n+1))=j) (fun _ => rfl) ?_ j
          intro j eq
          have e : b=g j := by simpa [f] using eq
          exact (KP.mem_irrefl_d K b (e.symm ▸ gb j)).elim
        · intro i j
          refine Fin.cases (motive := fun j => f i.succ = f j → i.succ=j) ?_ ?_ j
          · intro eq
            have e : g i=b := by simpa [f] using eq
            exact (KP.mem_irrefl_d K b (e ▸ gb i)).elim
          · intro j eq
            have e : g i=g j := by simpa [f] using eq
            exact congrArg Fin.succ (gi e)
      exact fun {i j} => uniq i j
    · intro i
      exact Fin.cases (motive := fun i => M.mem (f i) c)
        (by simpa [f] using suc.predecessor_mem)
        (fun j => by simpa [f] using (suc (g j)).mpr (.inl (gb j))) i

set_option maxHeartbeats 1800000 in
theorem gh_larson_sound_of_matching {w κ P L B τ E y z : M.Domain}
    (yf : M.IsSetFunctionFromTo J y w κ) (zf : M.IsSetFunctionFromTo J z w κ)
    (bf : M.IsSetFunction J B)
    (nt : ∀ p i a, GhLarsonNamePair τ p i a → M.mem a w)
    (links : GhLarsonLinkedRuns w P L B τ y z)
    (sound : GhLarsonSoundRun w P L B τ E y) :
    GhLarsonSoundRun w P L B τ E z := by
  intro Y' G' x range' xf filt' value'
  obtain ⟨subP',subY',nonempty',up',dir',dense'⟩ := filt'
  obtainₛ Y,yY := ⟪a ∈ κ | ∃ i, rd_entry0_sat_l(i,a,y)⟫
  obtainₛ G,gG := ⟪a ∈ P | ∃ i q, rd_entry0_sat_l(i,a,y) ∧ rd_entry0_sat_l(i,q,z) ∧ q ∈ G'⟫
  have range : GhLarsonRunRange y Y := by
    intro a
    exact (yY a).trans ⟨And.right,fun ⟨i,ia⟩ => ⟨yf.output_mem_of_pairMember ia,i,ia⟩⟩
  have fromY {a} (ay : M.mem a Y) : ∃ q, M.mem q Y' ∧ GhLarsonRunLink y z a q := by
    obtain ⟨i,ia⟩ := (range a).mp ay
    obtain ⟨q,_,iq⟩ := zf.2.2 i (yf.input_mem_of_pairMember ia)
    exact ⟨q,(range' q).mpr ⟨i,iq⟩,i,ia,iq⟩
  have fromZ {q} (qy : M.mem q Y') : ∃ a, M.mem a Y ∧ GhLarsonRunLink y z a q := by
    obtain ⟨i,iq⟩ := (range' q).mp qy
    obtain ⟨a,_,ia⟩ := yf.2.2 i (zf.input_mem_of_pairMember iq)
    exact ⟨a,(range a).mpr ⟨i,ia⟩,i,ia,iq⟩
  have subY : M.MemberSubset G Y := by
    intro a ag
    obtain ⟨_,i,_,ia,_,_⟩ := (gG a).mp ag
    exact (range a).mpr ⟨i,ia⟩
  have hit {a q} (l : GhLarsonRunLink y z a q) : M.mem a G ↔ M.mem q G' := by
    constructor
    · intro ag
      obtain ⟨_,i,r,ia,ir,rg⟩ := (gG a).mp ag
      exact ((links.same ⟨i,ia,ir⟩ l).mp rfl) ▸ rg
    · intro qg
      have aP := (links.condition l).mpr (subP' q qg)
      obtain ⟨i,ia,iq⟩ := l
      exact (gG a).mpr ⟨aP,i,q,ia,iq,qg⟩
  have filt : GhLarsonFilterOn P L B Y G := by
    refine ⟨fun a ag => ((gG a).mp ag).1,subY,?_,?_,?_,?_⟩
    · obtain ⟨q,qg⟩ := nonempty'
      obtain ⟨a,_,l⟩ := fromZ (subY' q qg)
      exact ⟨a,(hit l).mpr qg⟩
    · intro a ag b bP by' ab
      obtain ⟨q,_,l⟩ := fromY (subY a ag)
      obtain ⟨r,ry,k⟩ := fromY by'
      exact (hit k).mpr (up' q ((hit l).mp ag) r ((links.condition k).mp bP) ry ((links.order l k).mp ab))
    · intro a ag b bg
      obtain ⟨q,_,l⟩ := fromY (subY a ag)
      obtain ⟨r,_,k⟩ := fromY (subY b bg)
      obtain ⟨p,pg,pq,pr⟩ := dir' q ((hit l).mp ag) r ((hit k).mp bg)
      obtain ⟨c,_,u⟩ := fromZ (subY' p pg)
      exact ⟨c,(hit u).mpr pg,(links.order u l).mpr pq,(links.order u k).mpr pr⟩
    · intro a ay D aD
      obtain ⟨q,qy,l⟩ := fromY ay
      obtain ⟨D',qD'⟩ := (links.index l).mp ⟨D,aD⟩
      obtain ⟨r,rg,rD'⟩ := dense' q qy D' qD'
      obtain ⟨b,_,k⟩ := fromZ (subY' r rg)
      obtain ⟨U,aU,bU⟩ := (links.dense l k).mpr ⟨D',qD',rD'⟩
      exact ⟨b,(hit k).mpr rg,bf.2 a U D aU aD ▸ bU⟩
  have value : GhLarsonValueOn w τ G x := by
    intro i d
    refine (value' i d).trans ?_
    constructor
    · rintro ⟨iw,q,qg,qd⟩
      obtain ⟨a,_,l⟩ := fromZ (subY' q qg)
      exact ⟨iw,a,(hit l).mpr qg,(links.named l iw (nt q i d qd)).mpr qd⟩
    · rintro ⟨iw,a,ag,ad⟩
      obtain ⟨q,_,l⟩ := fromY (subY a ag)
      exact ⟨iw,q,(hit l).mp ag,(links.named l iw (nt a i d ad)).mp ad⟩
  exact sound Y G x range xf filt value

set_option maxHeartbeats 2100000 in
theorem gh_larson_linked_of_same_code {w κ N P L B τ o e y z c : M.Domain}
    (tags : Fin 6 → M.Domain) (tw : ∀ b, M.mem (tags b) w) (ti : Function.Injective tags)
    (np : Npair_d J w N) (ow : M.mem o w) (ne : o ≠ e)
    (yf : M.IsSetFunctionFromTo J y w κ) (zf : M.IsSetFunctionFromTo J z w κ)
    (yc : GhLarsonEncodedRun Z w N P L B τ (tags 0) (tags 1) (tags 2) (tags 3) (tags 4) (tags 5) o e y c)
    (zc : GhLarsonEncodedRun Z w N P L B τ (tags 0) (tags 1) (tags 2) (tags 3) (tags 4) (tags 5) o e z c) :
    GhLarsonLinkedRuns w P L B τ y z := by
  have tagEq (u v : Fin 6) : tags u = tags v ↔ u=v := ⟨fun h => ti h,congrArg tags⟩
  have bit (t : Fin 6) {i j d a b a' b' : M.Domain}
      (yi : Rd_entry_d i a y) (yj : Rd_entry_d j b y)
      (zi : Rd_entry_d i a' z) (zj : Rd_entry_d j b' z) (dw : M.mem d w) :
      GhLarsonCodeRelation P L B τ (tags 0) (tags 1) (tags 2) (tags 3) (tags 4) (tags 5) (tags t) a b j d ↔
      GhLarsonCodeRelation P L B τ (tags 0) (tags 1) (tags 2) (tags 3) (tags 4) (tags 5) (tags t) a' b' j d := by
    obtain ⟨v,vw,jd⟩ := np_total_l J np (yf.input_mem_of_pairMember yj) dw
    obtain ⟨u,uw,iv⟩ := np_total_l J np (yf.input_mem_of_pairMember yi) vw
    obtain ⟨k,_,tu⟩ := np_total_l J np (tw t) uw
    have slot : GhLarsonCodeSlot Z N k (tags t) i j d := ⟨u,v,tu,iv,jd⟩
    exact (gh_larson_code_read_relation Z np ne yf yc slot yi yj).symm.trans
      (gh_larson_code_read_relation Z np ne zf zc slot zi zj)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rintro a b a' b' ⟨i,yi,zi⟩ ⟨j,yj,zj⟩
    simpa [GhLarsonCodeRelation,GhEqual,tagEq] using bit 0 yi yj zi zj ow
  · rintro a a' ⟨i,yi,zi⟩
    simpa [GhLarsonCodeRelation,GhEqual,tagEq] using bit 1 yi yi zi zi ow
  · rintro a a' ⟨i,yi,zi⟩
    simpa [GhLarsonCodeRelation,GhEqual,tagEq] using bit 2 yi yi zi zi ow
  · rintro a b a' b' ⟨i,yi,zi⟩ ⟨j,yj,zj⟩
    simpa [GhLarsonCodeRelation,GhEqual,tagEq] using bit 3 yi yj zi zj ow
  · rintro a b a' b' ⟨i,yi,zi⟩ ⟨j,yj,zj⟩
    simpa [GhLarsonCodeRelation,GhEqual,tagEq] using bit 4 yi yj zi zj ow
  · rintro a a' j d ⟨i,yi,zi⟩ jw dw
    obtain ⟨b,_,yj⟩ := yf.2.2 j jw
    obtain ⟨b',_,zj⟩ := zf.2.2 j jw
    simpa [GhLarsonCodeRelation,GhEqual,tagEq] using bit 5 yi yj zi zj dw

set_option maxHeartbeats 1500000 in
/-- Use the actual image of sound plays under the continuous code.
Saturation, and hence equality with the literal inverse image, is
proved by transferring every selected filter and its same real value. -/
theorem gh_larson_sound_preimage {w R κ Runs N P L B τ o e E : M.Domain}
    (tags : Fin 6 → M.Domain) (tw : ∀ b, M.mem (tags b) w) (ti : Function.Injective tags)
    (real : Baire_d J w R) (np : Npair_d J w N) (runs : M.IsFunctionSpace J Runs w κ)
    (ow : M.mem o w) (ew : M.mem e w) (ne : o ≠ e)
    (bf : M.IsSetFunction J B) (nt : ∀ p i a, GhLarsonNamePair τ p i a → M.mem a w) :
    ∃ F C W, GhOrdinalContinuous w κ Runs R F ∧ M.MemberSubset C R ∧
      (∀ y, M.mem y W ↔ M.mem y Runs ∧ GhLarsonSoundRun w P L B τ E y) ∧
      GhOrdinalPreimage (M:=M) Runs C F W := by
  obtain ⟨F,cont,fr⟩ := gh_larson_run_code_continuous Z (P:=P) (L:=L) (B:=B) (τ:=τ)
    (t₀:=tags 0) (t₁:=tags 1) (t₂:=tags 2) (t₃:=tags 3) (t₄:=tags 4) (t₅:=tags 5) real np runs ow ew
  obtain ⟨W,wW⟩ := gh_larson_sound_payoff_exists Z w P L B τ E Runs
  obtainₛ C,cC := ⟪c ∈ R | ∃ z ∈ Runs, rd_entry0_sat_l(z,c,F) ∧ GhLarsonSoundRun(w,P,L,B,τ,E,z)⟫
  refine ⟨F,C,W,cont,fun c cc => ((cC c).mp cc).1,wW,fun y yw => ((wW y).mp yw).1,?_⟩
  intro y yr
  constructor
  · intro yw
    obtain ⟨c,cr,yc⟩ := (fn0_function_l K cont.1).2.2 y yr
    exact ⟨c,(cC c).mpr ⟨cr,y,yr,yc,((wW y).mp yw).2⟩,yc⟩
  · rintro ⟨c,cc,yc⟩
    obtain ⟨_,z,zr,zc,zsound⟩ := (cC c).mp cc
    have zf := (runs z).mp zr
    have yf := (runs y).mp yr
    have rel := gh_larson_linked_of_same_code Z tags tw ti np ow ne zf yf
      ((fr z c).mp zc).2 ((fr y c).mp yc).2
    exact (wW y).mpr ⟨yr,gh_larson_sound_of_matching Z zf yf bf nt rel zsound⟩

/-- The same exact-game no-second-player hypothesis supplies a
first-player strategy for the weaker sound payoff. No validity of an
arbitrary restricted code is asserted or needed for this conclusion. -/
theorem gh_larson_sound_iwin_of_no_second
    {w R θ κ H O Runs N P L B τ o e E Exact : M.Domain}
    (tags : Fin 6 → M.Domain) (tw : ∀ b, M.mem (tags b) w) (ti : Function.Injective tags)
    (real : Baire_d J w R) (np : Npair_d J w N)
    (det : GhOrdinalDeterminacy Z w R θ) (lt : M.mem κ θ) (nz : ∃ a, M.mem a κ)
    (hist : Fseq_space_d J w κ H) (runs : M.IsFunctionSpace J Runs w κ)
    (parity : Gs_parity_d (M:=M) w O) (ow : M.mem o w) (ew : M.mem e w) (ne : o ≠ e)
    (bf : M.IsSetFunction J B) (nt : ∀ p i a, GhLarsonNamePair τ p i a → M.mem a w)
    (exactRuns : M.MemberSubset Exact Runs) (exactSound : ∀ y, M.mem y Exact → GhLarsonSoundRun w P L B τ E y)
    (noSecond : ¬∃ s, GhOrdinalWin (M:=M) false w κ H O Runs Exact s) :
    ∃ W s, GhOrdinalWin (M:=M) true w κ H O Runs W s ∧
      (∀ y, M.mem y W ↔ M.mem y Runs ∧ GhLarsonSoundRun w P L B τ E y) := by
  obtain ⟨_,_,W,cont,cr,wW,pull⟩ :=
    gh_larson_sound_preimage Z tags tw ti real np runs ow ew ne bf nt (E:=E)
  have incl : M.MemberSubset Exact W := fun y ye => (wW y).mpr ⟨exactRuns y ye,exactSound y ye⟩
  obtain ⟨s,win⟩ := gh_larson_iwin_of_sound_pullback Z det lt nz hist runs parity cr cont pull incl noSecond
  exact ⟨W,s,win,wW⟩

theorem gh_larson_sound_iwin_on_ordinal
    {w R θ κ H O Runs P L B τ E Exact : M.Domain}
    (real : Baire_d J w R) (det : GhOrdinalDeterminacy Z w R θ)
    (lt : M.mem κ θ) (nz : ∃ a, M.mem a κ) (hist : Fseq_space_d J w κ H)
    (runs : M.IsFunctionSpace J Runs w κ) (parity : Gs_parity_d (M:=M) w O)
    (bf : M.IsSetFunction J B) (nt : ∀ p i a, GhLarsonNamePair τ p i a → M.mem a w)
    (exactRuns : M.MemberSubset Exact Runs) (exactSound : ∀ y, M.mem y Exact → GhLarsonSoundRun w P L B τ E y)
    (noSecond : ¬∃ s, GhOrdinalWin (M:=M) false w κ H O Runs Exact s) :
    ∃ W s, GhOrdinalWin (M:=M) true w κ H O Runs W s ∧
      (∀ y, M.mem y W ↔ M.mem y Runs ∧ GhLarsonSoundRun w P L B τ E y) := by
  obtain ⟨tags,tw,ti,_,_,_⟩ := larson_finite_tags Z real.1 6
  obtain ⟨N,np⟩ := npair_exists_l J Z real.1
  have ne : tags 0 ≠ tags 1 := fun eq => (by decide : (0 : Fin 6) ≠ 1) (ti eq)
  exact gh_larson_sound_iwin_of_no_second Z tags tw ti real np det lt nz hist runs parity
    (tw 0) (tw 1) ne bf nt exactRuns exactSound noSecond

#print axioms gh_larson_sound_of_matching
#print axioms gh_larson_linked_of_same_code
#print axioms gh_larson_sound_preimage
#print axioms gh_larson_sound_iwin_of_no_second
#print axioms gh_larson_sound_iwin_on_ordinal
end UltimateL.Intro.RankMarker
