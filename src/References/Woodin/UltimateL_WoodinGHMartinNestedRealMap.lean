import UltimateL_WoodinGHMartinNestedExit

/-! One simultaneous real embedding for the two true numbered input
neighbourhoods of Claim 3. A single internally chosen finite table shifts
the unused children at every old parent. No map or per-input routing
choices are presupposed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate GhMSShiftCode / ghMSShiftCode_m (A B h) in M using J,Z.1 :=
  ⟪Formula.satisfies_isBijectionFromTo_iff(h,A,B) ∧
    (∀ x y t u, rd_entry0_sat_l(x,t,h) → rd_entry0_sat_l(y,u,h) → (x ∈ y ↔ t ∈ u)) ∧
    (GhEqual(A,B) → ∀ x t, rd_entry0_sat_l(x,t,h) → GhEqual(x,t)) ∧
    (¬ GhEqual(A,B) → ∀ x t, rd_entry0_sat_l(x,t,h) → x ∈ t)⟫

private theorem ms_shift_code {A B h : M.Domain} : GhMSShiftCode Z A B h ↔ GhMSChildShift Z A B h :=
  ⟨fun ⟨f,o,eq,ne⟩ => ⟨f,o,eq,ne⟩,fun h => ⟨h.bijection,h.ordered,h.fixed,h.strict⟩⟩

set_predicate GhMSShiftAt / ghMSShiftAt_m (w D D' s h) in M using Z,J,Z.1 :=
  ⟪∃ n ∈ w, ∃ m ∈ w, Fn0_d(n,w,s) ∧ Formula.satisfies_isSuccessor_iff(m,n) ∧
    ∃ C C', GhMartinChildAlphabet(w,D,n,m,s,C) ∧ GhMartinChildAlphabet(w,D',n,m,s,C') ∧ GhMSShiftCode(C,C',h)⟫

variable {w R I e k l D D' Q F : M.Domain} (hw : M.IsOmega w)
    (idx : Fseq_space_d J w w I) (addr : M.IsSetInjectionFromTo J e I w) (mono : GhMSNumberMonotone (M:=M) w e)
    (kw : M.mem k w) (lw : M.mem l w) (kl : M.MemberSubset k l)
    (fin : Finite_d J w D) (words : ∀ s, M.mem s D → ∃ n, M.mem n w ∧ Fn0_d n w s)
    (dom : ∀ t, M.mem t D ↔ M.mem t I ∧ ∃ j, M.mem j k ∧ Rd_entry_d t j e)
    (dom' : ∀ t, M.mem t D' ↔ M.mem t I ∧ ∃ j, M.mem j l ∧ Rd_entry_d t j e)

include Z hw idx addr mono kw lw kl fin words dom dom' in
theorem gh_martin_nested_table :
    ∃ Q F, Fn0_d D Q F ∧ ∀ s h, Rd_entry_d s h F → GhMSShiftAt Z w D D' s h := by
  obtainₛ W,wr := ⟪w × w⟫ using J
  obtainₛ P,pr := ⟪𝒫(W)⟫
  have exists_row s (sd : M.mem s D) : ∃ h, M.mem h P ∧ GhMSShiftAt Z w D D' s h := by
    obtain ⟨n,nw,sf⟩ := words s sd
    obtain ⟨m,mn,mw⟩ := hw.1.2 n nw
    obtain ⟨C,C',h,ss,tt,shift⟩ := gh_martin_numbered_child_shift Z hw idx addr mono nw mw mn sf kw lw kl dom dom'
    have hf := fn0_of_function_l K shift.bijection.1.1
    refine ⟨h,(pr _).mpr ?_,n,nw,m,mw,sf,mn,C,C',ss,tt,(ms_shift_code Z).mpr shift⟩
    intro p ph
    obtain ⟨a,ac,d,dc,pa⟩ := hf.1 p ph
    exact (wr p).mpr ⟨a,((ss a).mp ac).1,d,((tt d).mp dc).1,pa⟩
  obtain ⟨o,zero,_⟩ := hw.1.1
  have op := (pr o).mpr (fun p po => (zero p po).elim)
  obtain ⟨n,nw,i,inj⟩ := fin
  obtainₛ V,vr := ⟪n ∪ P⟫
  obtainₛ A,_rel,read := ⟪j,h ∈ V | ∀ s ∈ D, rd_entry0_sat_l(s,j,i) → GhMSShiftAt(w,D,D',s,h)⟫ using J
  obtain ⟨g,gf,pick⟩ := ZF.finite_choice_l J Z hw nw (R:=A) (Y:=P) (by
    intro j jn
    have jv := (vr j).mpr (.inl jn)
    by_cases used : ∃ s, M.mem s D ∧ Rd_entry_d s j i
    · obtain ⟨s,sd,sj⟩ := used
      obtain ⟨h,hp,sh⟩ := exists_row s sd
      exact ⟨h,hp,(read j h).mpr ⟨jv,(vr h).mpr (.inr hp),fun u _ uj => inj.2 s u j sj uj ▸ sh⟩⟩
    · exact ⟨o,op,(read j o).mpr ⟨jv,(vr o).mpr (.inr op),fun s sd sj => (used ⟨s,sd,sj⟩).elim⟩⟩)
  obtain ⟨F,ff,fr⟩ := ZF.exists_compositionFunction Z J inj.1 gf
  refine ⟨P,F,fn0_of_function_l K ff,?_⟩
  intro s h sh
  obtain ⟨sd,j,sj,c,cd,cg⟩ := (fr s h).mp sh
  exact ((read _ _).mp ⟨c,cd,pick c cg⟩).2.2 s sd sj

set_predicate GhMSNestedPlay / ghMSNestedPlay_m (w D D' F x y) in M :=
  ⟪∃ k t s c a h d v, GhMartinCutCode(w,D,x,k,t,s,c,a) ∧
    rd_entry0_sat_l(s,h,F) ∧ rd_entry0_sat_l(a,d,h) ∧ GhMartinChange(w,k,d,x,y) ∧
      GhMartinCutCode(w,D',y,k,t,s,v,d)⟫

variable (root : ∀ n s, (∀ a, ¬ M.mem a n) → Fn0_d n w s → M.mem s D)
    (dd : M.MemberSubset D D') (table : Fn0_d D Q F)
    (row : ∀ s h, Rd_entry_d s h F → GhMSShiftAt Z w D D' s h)

include Z row in
private theorem ms_node {s h n m : M.Domain} (sf : Fn0_d n w s) (mn : M.SuccessorOf m n)
    (sh : Rd_entry_d s h F) : ∃ C C', GhMartinChildAlphabet (M:=M) w D n m s C ∧
      GhMartinChildAlphabet (M:=M) w D' n m s C' ∧ GhMSChildShift Z C C' h := by
  obtain ⟨n',_,m',_,sfn,mn',C,C',ss,tt,shift⟩ := row s h sh
  obtain rfl := sf.domain_eq_l Z.1 sfn
  obtain rfl := mn.eq Z.1 mn'
  exact ⟨C,C',ss,tt,(ms_shift_code Z).mp shift⟩

include Z hw in
private theorem ms_cut_unique {x k t s c a l m u v b : M.Domain} (xf : Fn0_d w w x)
    (A : GhMartinFirstExit (M:=M) w D x k t s c a) (B : GhMartinFirstExit (M:=M) w D x l m u v b) :
    k=l ∧ t=m ∧ s=u ∧ c=v ∧ a=b := by
  have eq : t=m := (KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem A.tw) ((hw.isOrdinal K).mem B.tw)).elim id
    (fun alt => alt.elim (fun lt => (A.child_missing (B.earlier t c lt A.child A.child_prefix)).elim)
      (fun lt => (B.child_missing (A.earlier m v lt B.child B.child_prefix)).elim))
  subst m
  obtain rfl := A.successor.predecessor_eq Z.1 ((hw.isOrdinal K).mem A.kw) B.successor
  have fx := (fn0_function_l K xf).1
  have one {n u v} (uf : Fn0_d n w u) (vf : Fn0_d n w v) (ux : M.MemberSubset u x) (vx : M.MemberSubset v x) :
      u=v := ((ds_restrict_iff_l J (fn0_function_l K uf) fx).mpr ux).eq Z.1
        ((ds_restrict_iff_l J (fn0_function_l K vf) fx).mpr vx)
  obtain rfl := one A.previous B.previous A.previous_prefix B.previous_prefix
  obtain rfl := one A.child B.child A.child_prefix B.child_prefix
  exact ⟨rfl,rfl,rfl,rfl,(fn0_function_l K A.child).1.2 _ _ _ A.digit B.digit⟩

include Z hw fin words root dd table row in
theorem gh_martin_nested_real_map (real : Baire_d J w R) :
    ∃ π, M.IsSetInjectionFromTo J π R R ∧ ∀ x y, Rd_entry_d x y π ↔
      M.mem x R ∧ M.mem y R ∧ GhMSNestedPlay (M:=M) w D D' F x y := by
  obtainₛ π,pf,pr := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ GhMSNestedPlay(w,D,D',F,x,y)⟫ using J
  case total =>
    intro x xr
    have xf := fn0_of_function_l K ((real.2 _).mp xr)
    obtain ⟨k,t,s,c,a,ex⟩ := gh_martin_first_exit Z hw fin words root xf
    obtain ⟨h,_,sh⟩ := table.2.1 s ex.previous_fixed
    obtain ⟨C,C',ss,tt,shift⟩ := ms_node Z row ex.previous ex.successor sh
    obtain ⟨y,v,d,yf,ad,g,ey,_,_⟩ := gh_martin_nested_exit Z hw dd ex xf ss tt shift
    exact ⟨y,(real.2 y).mpr (fn0_function_l K yf),k,t,s,c,a,h,d,v,gh_martin_cut_code.mpr ex,
      sh,ad,g,gh_martin_cut_code.mpr ey⟩
  case unique =>
    rintro x xr y y' ⟨yr,k,t,s,c,a,h,d,v,ex,sh,ad,g,_⟩ ⟨yr',l,m,s',c',a',h',d',v',ex',sh',ad',g',_⟩
    have ex1 := gh_martin_cut_code.mp ex
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ms_cut_unique Z hw (fn0_of_function_l K ((real.2 _).mp xr)) ex1 (gh_martin_cut_code.mp ex')
    obtain rfl := (fn0_function_l K table).1.2 _ _ _ sh sh'
    obtain ⟨_,_,_,_,shift⟩ := ms_node Z row ex1.previous ex1.successor sh
    obtain rfl := shift.bijection.1.1.1.2 _ _ _ ad ad'
    exact ((real.2 _).mp yr).1.1.eq_of_pairMember_iff Z.1 ((real.2 _).mp yr').1.1 (fun i b => (g i b).trans (g' i b).symm)
  refine ⟨π,⟨pf,?_⟩,pr⟩
  intro x x' y xy xy'
  obtain ⟨xr,yr,k,t,s,c,a,h,d,v,ex,sh,ad,g,ey⟩ := (pr _ _).mp xy
  obtain ⟨xr',_,l,m,s',c',a',h',d',v',ex',sh',ad',g',ey'⟩ := (pr _ _).mp xy'
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ms_cut_unique Z hw (fn0_of_function_l K ((real.2 _).mp yr)) (gh_martin_cut_code.mp ey) (gh_martin_cut_code.mp ey')
  obtain rfl := (fn0_function_l K table).1.2 _ _ _ sh sh'
  have ex1 := gh_martin_cut_code.mp ex
  have ex2 := gh_martin_cut_code.mp ex'
  obtain ⟨_,_,_,_,shift⟩ := ms_node Z row ex1.previous ex1.successor sh
  obtain rfl := shift.bijection.1.2 _ _ _ ad ad'
  apply Fn0_d.ext_l Z.1 (fn0_of_function_l K ((real.2 _).mp xr)) (fn0_of_function_l K ((real.2 _).mp xr'))
  intro i iw
  by_cases eq : i=k
  · subst i
    obtain ⟨b,ba,bc⟩ := ex1.digit
    obtain ⟨b',ba',bc'⟩ := ex2.digit
    exact ⟨a,⟨b,ba,ex1.child_prefix b bc⟩,⟨b',ba',ex2.child_prefix b' bc'⟩⟩
  · obtain ⟨b,_,ib⟩ := ((real.2 _).mp xr).2.2 i iw
    have iy := (g i b).mpr ⟨iw,.inr ⟨eq,ib⟩⟩
    exact ⟨b,ib,((((g' i b).mp iy).2).resolve_left (fun h => eq h.1)).2⟩

include Z in
private theorem ms_nest_move_prefix {n m s x y : M.Domain} (sf : Fn0_d m w s)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y) (mn : M.MemberSubset m n)
    (agree : GhMartinAgree (M := M) n x y) (sx : M.MemberSubset s x) : M.MemberSubset s y := by
  have fs := fn0_function_l K sf
  have r := (ds_restrict_iff_l J fs (fn0_function_l K xf).1).mpr sx
  have ry : M.IsRestrictionOf J s y m := ⟨r.1,fun i b => (r.2 i b).trans
    (and_congr_right fun im => agree i (mn i im) b)⟩
  exact (ds_restrict_iff_l J fs (fn0_function_l K yf).1).mp ry

include Z hw in
private theorem ms_nest_move_cut {n x y k t s c a : M.Domain} (nw : M.mem n w) (kn : M.mem k n)
    (xf : Fn0_d w w x) (yf : Fn0_d w w y) (agree : GhMartinAgree (M := M) n x y)
    (e : GhMartinFirstExit (M := M) w D x k t s c a) : GhMartinFirstExit (M := M) w D y k t s c a := by
  have tn : M.MemberSubset t n := fun j jt => ((e.successor j).mp jt).elim
    (fun jk => ((hw.isOrdinal K).mem nw).transitive k kn j jk)
    (fun eq => (Z.1.eq_of_same_members j k eq).symm ▸ kn)
  refine ⟨e.kw,e.tw,e.successor,e.previous,ms_nest_move_prefix Z e.previous xf yf
    (fun i ik => tn i ((e.successor i).mpr (.inl ik))) agree e.previous_prefix,e.previous_fixed,
    e.child,ms_nest_move_prefix Z e.child xf yf tn agree e.child_prefix,e.child_missing,e.digit,?_⟩
  exact fun j v jt vf vy => e.earlier j v jt vf
    (ms_nest_move_prefix Z vf yf xf (fun i ij => tn i (((hw.isOrdinal K).mem e.tw).transitive j jt i ij))
      (fun i h b => (agree i h b).symm) vy)

include Z hw table row in
theorem gh_martin_nested_lipschitz {n x x' y y' : M.Domain} (nw : M.mem n w)
    (xf : Fn0_d w w x) (x'f : Fn0_d w w x') (same : GhMartinAgree (M:=M) n x x')
    (p : GhMSNestedPlay (M:=M) w D D' F x y) (q : GhMSNestedPlay (M:=M) w D D' F x' y') :
    GhMartinAgree (M:=M) n y y' := by
  obtain ⟨k,t,s,c,a,h,d,v,ex,sh,ad,g,_⟩ := p
  obtain ⟨k',t',s',c',a',h',d',v',ex',sh',ad',g',_⟩ := q
  have p1 := gh_martin_cut_code.mp ex
  have p2 := gh_martin_cut_code.mp ex'
  by_cases kn : M.mem k n
  · have cut := ms_nest_move_cut Z hw nw kn xf x'f same p1
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ms_cut_unique Z hw x'f cut p2
    obtain rfl := (fn0_function_l K table).1.2 _ _ _ sh sh'
    obtain ⟨_,_,_,_,shift⟩ := ms_node Z row p1.previous p1.successor sh
    obtain rfl := shift.bijection.1.1.1.2 _ _ _ ad ad'
    intro i hi b
    exact (g i b).trans ((and_congr_right fun _ => or_congr Iff.rfl
      (and_congr Iff.rfl (same i hi b))).trans (g' i b).symm)
  · have k'n : ¬ M.mem k' n := by
      intro hn
      have cut := ms_nest_move_cut Z hw nw hn x'f xf (fun i hi b => (same i hi b).symm) p2
      exact kn ((ms_cut_unique Z hw xf cut p1).1 ▸ hn)
    intro i hi b
    have iw := hw.transitive K n nw i hi
    have other {k d x y} (c : GhMartinChange (M:=M) w k d x y) (ik : i≠k) :
        Rd_entry_d i b y ↔ Rd_entry_d i b x :=
      ⟨fun yy => ((((c i b).mp yy).2).resolve_left (fun z => ik z.1)).2,
        fun xx => (c i b).mpr ⟨iw,.inr ⟨ik,xx⟩⟩⟩
    exact (other g (fun eq => kn (eq ▸ hi))).trans ((same i hi b).trans
      (other g' (fun eq => k'n (eq ▸ hi))).symm)

include Z hw in
/-- Across the REAL map's image, exactly the old parents occur at the
new first exit. It is impossible for an image input to take a newly fixed
child at its old exit. -/
theorem gh_martin_nested_image_parent {x y k t s c a : M.Domain} (yf : Fn0_d w w y)
    (p : GhMSNestedPlay (M:=M) w D D' F x y) (new : GhMartinFirstExit (M:=M) w D' y k t s c a) :
    M.mem s D := by
  obtain ⟨k',t',s',_,_,_,_,v,old,_,_,_,ey⟩ := p
  obtain ⟨_,_,eq,_,_⟩ := ms_cut_unique Z hw yf (gh_martin_cut_code.mp ey) new
  exact eq ▸ (gh_martin_cut_code.mp old).previous_fixed

include Z hw table row in
/-- On its actual image the nested real embedding also reflects finite
prefix agreement. No arbitrary extension of an inverse to all reals is meant. -/
theorem gh_martin_nested_inverse_lipschitz {n x x' y y' : M.Domain} (nw : M.mem n w)
    (xf : Fn0_d w w x) (x'f : Fn0_d w w x') (yf : Fn0_d w w y) (y'f : Fn0_d w w y')
    (same : GhMartinAgree (M:=M) n y y') (p : GhMSNestedPlay (M:=M) w D D' F x y)
    (q : GhMSNestedPlay (M:=M) w D D' F x' y') : GhMartinAgree (M:=M) n x x' := by
  obtain ⟨k,t,s,c,a,h,d,v,old,sh,ad,g,new⟩ := p
  obtain ⟨k',t',s',c',a',h',d',v',old',sh',ad',g',new'⟩ := q
  have p1 := gh_martin_cut_code.mp new
  have p2 := gh_martin_cut_code.mp new'
  have pre1 := gh_martin_cut_code.mp old
  have pre2 := gh_martin_cut_code.mp old'
  have transfer {i b k d x y} (hi : M.mem i n) (chg : GhMartinChange (M:=M) w k d x y)
      (ne : i≠k) : Rd_entry_d i b x ↔ Rd_entry_d i b y :=
    ⟨fun ib => (chg i b).mpr ⟨hw.transitive K n nw i hi,.inr ⟨ne,ib⟩⟩,
      fun ib => ((((chg i b).mp ib).2).resolve_left (fun h => ne h.1)).2⟩
  by_cases kn : M.mem k n
  · have cut := ms_nest_move_cut Z hw nw kn yf y'f same p1
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := ms_cut_unique Z hw y'f cut p2
    obtain rfl := (fn0_function_l K table).1.2 _ _ _ sh sh'
    obtain ⟨_,_,_,_,shift⟩ := ms_node Z row p1.previous p1.successor sh
    obtain rfl := shift.bijection.1.2 _ _ _ ad ad'
    intro i hi b
    by_cases e : i=k
    · subst i
      obtain ⟨v₁,v₁p,vc⟩ := pre1.digit
      obtain ⟨v₂,v₂p,vc'⟩ := pre2.digit
      have ix : Rd_entry_d k a x := ⟨v₁,v₁p,pre1.child_prefix v₁ vc⟩
      have ix' : Rd_entry_d k a x' := ⟨v₂,v₂p,pre2.child_prefix v₂ vc'⟩
      exact ⟨fun ib => (fn0_function_l K xf).1.2 _ _ _ ix ib ▸ ix',
        fun ib => (fn0_function_l K x'f).1.2 _ _ _ ix' ib ▸ ix⟩
    · exact (transfer hi g e).trans ((same i hi b).trans (transfer hi g' e).symm)
  · have k'n : ¬ M.mem k' n := by
      intro hn
      have cut := ms_nest_move_cut Z hw nw hn y'f yf (fun i hi b => (same i hi b).symm) p2
      exact kn ((ms_cut_unique Z hw yf cut p1).1 ▸ hn)
    intro i hi b
    exact (transfer hi g (fun e => kn (e ▸ hi))).trans
      ((same i hi b).trans (transfer hi g' (fun e => k'n (e ▸ hi))).symm)

#print axioms gh_martin_nested_inverse_lipschitz

#print axioms gh_martin_nested_lipschitz
#print axioms gh_martin_nested_image_parent
#print axioms gh_martin_nested_table
#print axioms gh_martin_nested_real_map
end UltimateL.Intro.RankMarker
