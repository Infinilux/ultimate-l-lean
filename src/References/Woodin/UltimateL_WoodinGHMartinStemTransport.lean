import UltimateL_WoodinGHMartinResponseStrategy

/-! Conjugation of an actual Lipschitz map fixing a cylinder by the
prefix/strip maps of that cylinder. Both the tail graph and the resulting
response strategy use the internal natural arithmetic, including at
nonstandard prefixes, rather than external lists. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w R n σ I E O f : M.Domain} (real : Baire_d J w R) (nw : M.mem n w)

include Z real nw in
private theorem ms_add_not_early {j i : M.Domain} (jw : M.mem j w) (sum : M.IsOrdinalAddition J i n j) :
    ¬ M.mem i n := by
  have ord := real.1.isOrdinal K
  intro early
  rcases ZF.ordinalAddition_left_eq_or_mem Z J (ord.mem jw) sum with eq|lt
  · exact KP.mem_irrefl_d K i (eq ▸ early)
  · exact KP.mem_irrefl_d K n ((ord.mem nw).transitive i early n lt)

include Z real nw in
theorem gh_martin_paste_digit {u x i j d : M.Domain} (p : GhMSPaste Z w n σ u x)
    (jw : M.mem j w) (sum : M.IsOrdinalAddition J i n j) : Rd_entry_d i d x ↔ Rd_entry_d j d u := by
  have ord := real.1.isOrdinal K
  have iw := ZF.ordinalAddition_mem_omega Z J real.1 nw jw sum
  constructor
  · intro e
    obtain ⟨k,kw,add,kd⟩ := ((p i iw d).mp e).resolve_left (fun h => ms_add_not_early Z real nw jw sum h.1)
    exact ZF.ordinalAddition_right_injective Z J (ord.mem nw) (ord.mem kw) (ord.mem jw) add sum ▸ kd
  · exact fun e => (p i iw d).mpr (.inr ⟨j,jw,sum,e⟩)

include Z real nw in
private theorem ms_paste_head {u x : M.Domain} (p : GhMSPaste Z w n σ u x) : GhMartinAgree (M := M) n σ x := by
  intro i hi d
  have iw := real.1.transitive K n nw i hi
  exact ⟨fun sd => (p i iw d).mpr (.inl ⟨hi,sd⟩),fun xd => (((p i iw d).mp xd).resolve_right
    (fun ⟨_,jw,add,_⟩ => ms_add_not_early Z real nw jw add hi)).2⟩

include Z real nw in
/-- A real in the fixed cylinder has a model-internal tail. -/
theorem gh_martin_tail_of_stem {q : M.Domain} (qr : M.mem q R) (same : GhMartinAgree (M := M) n σ q) :
    ∃ b, M.mem b R ∧ GhMSPaste Z w n σ b q := by
  have ord := real.1.isOrdinal K
  have qf := (real.2 q).mp qr
  obtainₛ (point) b,bf,br := ⟪j ∈ w ↦ d ∈ w | ∃ i ∈ w, ordAdd(i,n,j) ∧ rd_entry0_sat_l(i,d,q)⟫ using J
  case value =>
    intro j jw
    obtain ⟨i,ij,un⟩ := ZF.ordinalAddition_existsUnique Z J n (ord.mem jw)
    have iw := ZF.ordinalAddition_mem_omega Z J real.1 nw jw ij
    obtain ⟨d,dw,id'⟩ := qf.2.2 i iw
    refine ⟨d,dw,⟨i,iw,ij,id'⟩,?_⟩
    rintro d' ⟨i',_,ij',id''⟩
    obtain rfl := (un i' ij').symm
    exact qf.1.2 i d d' id' id''
  refine ⟨b,(real.2 b).mpr bf,?_⟩
  intro i iw d
  constructor
  · intro qd
    rcases KP.ordinal_trichotomy_l K (ord.mem iw) (ord.mem nw) with eq|early|late
    · subst i
      obtain ⟨z,empty,zw⟩ := real.1.1.1
      have add : M.IsOrdinalAddition J n n z := (ZF.ordinalAddition_zero_iff Z J empty).mpr rfl
      exact .inr ⟨z,zw,add,(br z d).mpr ⟨zw,n,nw,add,qd⟩⟩
    · exact .inl ⟨early,(same i early d).mpr qd⟩
    · obtain ⟨j,sum,_⟩ := ZF.ordinalAddition_existsUnique_rightRemainder Z J (ord.mem nw) (ord.mem iw) late
      have jo : M.IsOrdinal j := sum.elim fun _ h => h.1.1.1
      have jw := (ZF.ordinalAddition_right_eq_or_mem Z J (ord.mem nw) jo sum).elim
        (fun eq => eq.symm ▸ iw) (fun ji => ord.transitive i iw j ji)
      exact .inr ⟨j,jw,sum,(br j d).mpr ⟨jw,i,iw,sum,qd⟩⟩
  · rintro (⟨hi,sd⟩|⟨j,jw,sum,jd⟩)
    · exact (same i hi d).mp sd
    · obtain ⟨_,i',_,sum',qd⟩ := (br j d).mp jd
      obtain ⟨_,_,un⟩ := ZF.ordinalAddition_existsUnique Z J n (ord.mem jw)
      exact ((un i' sum').trans (un i sum).symm) ▸ qd

include Z real nw in
theorem gh_martin_strip_unique {a b p : M.Domain} (ar : M.mem a R) (br : M.mem b R)
    (u : GhMSPaste Z w n σ a p) (v : GhMSPaste Z w n σ b p) : a=b := by
  have af := (real.2 a).mp ar
  have bf := (real.2 b).mp br
  apply af.1.1.eq_of_pairMember_iff Z.1 bf.1.1
  intro j d
  by_cases jw : M.mem j w
  · obtain ⟨i,add,_⟩ := ZF.ordinalAddition_existsUnique Z J n ((real.1.isOrdinal K).mem jw)
    exact (gh_martin_paste_digit Z real nw u jw add).symm.trans (gh_martin_paste_digit Z real nw v jw add)
  · exact iff_of_false (fun e => jw (af.input_mem_of_pairMember e)) (fun e => jw (bf.input_mem_of_pairMember e))

set_predicate GhMSCylinderMap / ghMSCylinderMap_m (w R n σ f x y) in M using Z, J :=
  ⟪∃ p ∈ R, ∃ q ∈ R, GhMSPaste(w,n,σ,x,p) ∧ rd_entry0_sat_l(p,q,f) ∧ GhMSPaste(w,n,σ,y,q)⟫

variable (sf : Fn0_d w w σ) (ff : Fn0_d R R f)
  (fixes : ∀ p q a, Rd_entry_d p q f → GhMSPaste Z w n σ a p → GhMartinAgree (M := M) n p q)
  (causal : ∀ i, M.mem i w → ∀ x y x' y', Rd_entry_d x y f → Rd_entry_d x' y' f →
    GhMartinAgree (M := M) i x x' → GhMartinAgree (M := M) i y y')

include real nw sf ff fixes causal in
theorem gh_martin_cylinder_response :
    ∃ g, Fn0_d R R g ∧ (∀ x y, Rd_entry_d x y g ↔ M.mem x R ∧ M.mem y R ∧
      GhMSCylinderMap Z w R n σ f x y) ∧
      ∀ i, M.mem i w → ∀ x y x' y', Rd_entry_d x y g → Rd_entry_d x' y' g →
        GhMartinAgree (M := M) i x x' → GhMartinAgree (M := M) i y y' := by
  obtainₛ (point) g,gf,gr := ⟪x ∈ R ↦ y ∈ R | y ∈ R ∧ GhMSCylinderMap(w,R,n,σ,f,x,y)⟫ using J
  case total =>
    intro x xr
    obtain ⟨p,pr,px⟩ := gh_martin_paste_exists Z real nw sf (fn0_of_function_l K ((real.2 x).mp xr))
    obtain ⟨q,qr,pq⟩ := ff.2.1 p pr
    obtain ⟨y,yr,qy⟩ := gh_martin_tail_of_stem Z real nw qr (fun i h d =>
      (ms_paste_head Z real nw px i h d).trans (fixes p q x pq px i h d))
    exact ⟨y,yr,p,pr,q,qr,px,pq,qy⟩
  case unique =>
    rintro x _ y z ⟨yr,p,pr,q,_,px,pq,qy⟩ ⟨zr,p',pr',q',_,px',pq',qz⟩
    obtain rfl := gh_martin_paste_unique Z (fn0_of_function_l K ((real.2 p).mp pr))
      (fn0_of_function_l K ((real.2 p').mp pr')) px px'
    obtain rfl := (fn0_function_l K ff).1.2 p q q' pq pq'
    exact gh_martin_strip_unique Z real nw yr zr qy qz
  refine ⟨g,fn0_of_function_l K gf,gr,?_⟩
  intro m mw x y x' y' xy xy' near
  obtain ⟨_,_,p,pr,q,qr,px,pq,qy⟩ := (gr x y).mp xy
  obtain ⟨_,_,p',pr',q',qr',px',pq',qy'⟩ := (gr x' y').mp xy'
  have ord := real.1.isOrdinal K
  obtain ⟨l,nm,_⟩ := ZF.ordinalAddition_existsUnique Z J n (ord.mem mw)
  have lw := ZF.ordinalAddition_mem_omega Z J real.1 nw mw nm
  have pp : GhMartinAgree (M := M) l p p' := by
    intro i il d
    rcases (ZF.ordinalAddition_mem_iff Z J (ord.mem mw) nm).mp il with h|⟨j,jm,ij⟩
    · exact (ms_paste_head Z real nw px i h d).symm.trans (ms_paste_head Z real nw px' i h d)
    · have jw := ord.transitive m mw j jm
      exact (gh_martin_paste_digit Z real nw px jw ij).trans ((near j jm d).trans
        (gh_martin_paste_digit Z real nw px' jw ij).symm)
  have qq := causal l lw p q p' q' pq pq' pp
  intro j jm d
  have jw := ord.transitive m mw j jm
  obtain ⟨i,ij,_⟩ := ZF.ordinalAddition_existsUnique Z J n (ord.mem jw)
  exact (gh_martin_paste_digit Z real nw qy jw ij).symm.trans
    ((qq i ((ZF.ordinalAddition_mem_iff Z J (ord.mem mw) nm).mpr (.inr ⟨j,jm,ij⟩)) d).trans
       (gh_martin_paste_digit Z real nw qy' jw ij))

/-- I's actual payoff in Moschovakis' comparison game G(u;α,β).
The raw first and second plays are pasted onto the common stem, evaluated
at their respective codes, and compared using the given original norm V. -/
set_predicate GhMSNormLoss / ghMSNormLoss_m (w R n σ e α β V E O r) in M using Z, J, Z.1 :=
  ⟪∃ x ∈ R, ∃ y ∈ R, ∃ p ∈ R, ∃ q ∈ R, ∃ a ∈ R, ∃ b ∈ R,
    Re_d(E,r,x) ∧ Re_d(O,r,y) ∧ GhMSPaste(w,n,σ,x,p) ∧ GhMSPaste(w,n,σ,y,q) ∧
    GhMSEval(w,e,α,p,a) ∧ GhMSEval(w,e,β,q,b) ∧
    ¬ ∃ i j, rd_entry0_sat_l(a,i,V) ∧ rd_entry0_sat_l(b,j,V) ∧ i ⊆ j⟫

set_predicate GhMSNormLE / ghMSNormLE_m (w R I n σ e α β V E O) in M using Z, J, Z.1 :=
  ⟪∃ Pay S, (∀ r, r ∈ Pay ↔ (r ∈ R ∧ GhMSNormLoss(w,R,n,σ,e,α,β,V,E,O,r))) ∧
    gm_win_sat_l[false] (w,R,I,Pay,S)⟫

/-- The comparison relation on a set of good codes is itself an actual set;
its defining witnesses are native strategies of the original comparison game. -/
theorem gh_martin_norm_relation (w R I n σ e V E O B : M.Domain) :
    ∃ W, M.IsSetRelationOn J W B ∧ ∀ α β, Rd_entry_d α β W ↔
      M.mem α B ∧ M.mem β B ∧ GhMSNormLE Z w R I n σ e α β V E O := by
  obtainₛ W,wr,rd := ⟪α,β ∈ B | GhMSNormLE(w,R,I,n,σ,e,α,β,V,E,O)⟫ using J
  exact ⟨W,wr,rd⟩

include real nw sf ff fixes causal in
theorem gh_martin_embedding_wins_norm {A κ V e α β : M.Domain}
    (space : Fseq_space_d J w w I) (clock : GhExactClock Z w E O)
    (good : GhMSGood (M := M) w R e A α) (norm : Fn0_d A κ V)
    (embed : ∀ p q a b, Rd_entry_d p q f → M.mem a R → M.mem b R →
      GhMSEval (M := M) w e α p a → GhMSEval (M := M) w e β q b → a = b) :
    GhMSNormLE Z w R I n σ e α β V E O := by
  obtain ⟨g,gf,gr,lip⟩ := gh_martin_cylinder_response Z real nw sf ff fixes causal
  obtain ⟨S,strategy,follows⟩ := gh_martin_real_response_strategy Z real space clock gf lip
  obtainₛ Pay,pay := ⟪r ∈ R | GhMSNormLoss(w,R,n,σ,e,α,β,V,E,O,r)⟫
  refine ⟨Pay,S,pay,strategy,?_⟩
  intro r rr rule bad
  obtain ⟨_,x,_,y,_,p,pr,q,qr,a,ar,b,br,rx,ry,px,qy,evalA,evalB,no⟩ := (pay r).mp bad
  obtain ⟨_,_,p',pr',q',qr',px',pq,qy'⟩ := (gr x y).mp (follows r x y rr rx ry rule)
  obtain rfl := gh_martin_paste_unique Z (fn0_of_function_l K ((real.2 p).mp pr))
    (fn0_of_function_l K ((real.2 p').mp pr')) px px'
  obtain rfl := gh_martin_paste_unique Z (fn0_of_function_l K ((real.2 q).mp qr))
    (fn0_of_function_l K ((real.2 q').mp qr')) qy qy'
  obtain rfl := embed p q a b pq ar br evalA evalB
  obtain ⟨v,_,av⟩ := norm.2.1 a (good p pr a ar evalA)
  exact no ⟨v,v,av,av,fun _ => id⟩

#print axioms gh_martin_norm_relation
#print axioms gh_martin_embedding_wins_norm

#print axioms gh_martin_cylinder_response
#print axioms gh_martin_paste_digit
#print axioms gh_martin_strip_unique
end UltimateL.Intro.RankMarker
