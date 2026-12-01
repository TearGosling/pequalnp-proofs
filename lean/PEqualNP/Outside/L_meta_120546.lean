import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120546_aux

namespace Lower120546
abbrev Fn (n : Nat) := (Fin n → Bool) → Bool
def start {n : Nat} : List (Fn n) := [fun _ => false, fun _ => true] ++ (List.ofFn (fun i : Fin n => [fun x => x i, fun x => !(x i)])).flatten
inductive Run {n : Nat} : List (Fn n) → Nat → Fn n → Prop
  | stop {v k t} : t ∈ v → Run v k t
  | step {v k t a b} : a ∈ v → b ∈ v → Run (v ++ [fun x => a x && b x, fun x => !(a x && b x)]) k t → Run v (k + 1) t
end Lower120546

namespace Pin120546
open Lower120546
abbrev inv {n} (f : Fn n) : Fn n := fun x => !(f x)
abbrev meet {n} (a b : Fn n) : Fn n := fun x => a x && b x
abbrev Has {n} (S : List (Fn n)) (f : Fn n) := f ∈ S ∧ inv f ∈ S
abbrev Both {n} (S : List (Fn n)) := Has S (fun _ => false)
abbrev Const {n} (f : Fn n) := ∃ c, ∀ x, f x = c
def append {n} (S : List (Fn n)) (a b : Fn n) := S ++ [meet a b, inv (meet a b)]
private theorem neg2 {n} (f : Fn n) : inv (inv f) = f := by funext x; simp
private theorem swap {n S} {f : Fn n} (h : Has S f) : Has S (inv f) := ⟨h.2, by rw [neg2]; exact h.1⟩
private theorem old {n S} {f a b : Fn n} (h : Has S f) : Has (append S a b) f := ⟨List.mem_append_left _ h.1, List.mem_append_left _ h.2⟩
private theorem fresh {n} (S : List (Fn n)) (a b : Fn n) : Has (append S a b) (meet a b) := by constructor <;> apply List.mem_append_right <;> simp
private theorem extend {n m} {S : List (Fn n)} {D : List (Fn m)} {a b : Fn n} (p : (Fin m → Bool) → (Fin n → Bool)) (base : ∀ f ∈ S, Has D (f ∘ p)) (h : Has D ((meet a b) ∘ p)) : ∀ f ∈ append S a b, Has D (f ∘ p) := by
  intro f hf; rcases List.mem_append.mp hf with hf | hf; exact base _ hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl; exact h; exact swap h
private theorem absorb {n} {S : List (Fn n)} {a b : Fn n} (z : Both S) (ha : Has S a) (hb : Has S b) (h : Const a ∨ Const b) : Has S (meet a b) := by
  rcases h with ⟨c, h⟩ | ⟨c, h⟩ <;> cases c
  · simpa only [show meet a b = fun _ => false by funext x; simp [meet, h]] using z
  · simpa only [show meet a b = b by funext x; simp [meet, h]] using hb
  · simpa only [show meet a b = fun _ => false by funext x; simp [meet, h]] using z
  · simpa only [show meet a b = a by funext x; simp [meet, h]] using ha

theorem weaken {n S k} {f : Fn n} (h : Run S k f) : ∀ {l}, k ≤ l → Run S l f := by
  induction h with
  | stop ht => intro l _; exact .stop ht
  | @step v k t a b ha hb h ih => intro l hl; obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0); exact .step ha hb (ih (by omega))

theorem project {n m S k} {t : Fn n} (h : Run S k t) (p : (Fin m → Bool) → (Fin n → Bool)) (D : List (Fn m)) (base : ∀ f ∈ S, Has D (f ∘ p)) : Run D k (t ∘ p) := by
  induction h generalizing D with
  | stop ht => exact .stop (base _ ht).1
  | @step v k t a b ha hb h ih =>
    apply Run.step (base _ ha).1 (base _ hb).1; apply ih; exact extend p (fun f hf => old (base f hf)) (fresh _ _ _)

theorem save {n m S k} {t : Fn n} (h : Run S k t) (p : (Fin m → Bool) → (Fin n → Bool)) (Stable : Fn n → Prop)
    (nand : ∀ a b, Stable a → Stable b → Stable (meet a b)) (neg : ∀ f, Stable f → Stable (inv f))
    (nt : ¬Stable t) (nc : ¬Const (t ∘ p)) (bank : ∀ f ∈ S, Stable f ∨ Const (f ∘ p))
    (D : List (Fn m)) (constants : Both D) (base : ∀ f ∈ S, Has D (f ∘ p)) : ∃ l, l + 1 ≤ k ∧ Run D l (t ∘ p) := by
  classical
  induction h generalizing D with
  | stop ht => exact False.elim ((bank _ ht).elim nt nc)
  | @step v k t a b ha hb h ih =>
    by_cases sab : Stable a ∧ Stable b
    · have st := nand a b sab.1 sab.2
      have next : ∀ f ∈ append v a b, Stable f ∨ Const (f ∘ p) := by
        intro f hf; rcases List.mem_append.mp hf with hf | hf; exact bank _ hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl; exact Or.inl st; exact Or.inl (neg _ st)
      obtain ⟨l, hl, hr⟩ := ih nt nc next _ (old constants) (extend p (fun f hf => old (base f hf)) (fresh _ _ _))
      exact ⟨l + 1, by omega, .step (base _ ha).1 (base _ hb).1 hr⟩
    · have ca : Const (a ∘ p) ∨ Const (b ∘ p) := by rcases bank a ha with h | h <;> rcases bank b hb with j | j <;> tauto
      have hit := absorb constants (base _ ha) (base _ hb) ca
      exact ⟨k, by omega, project h p D (extend p base hit)⟩

theorem saveTwo {n m S k} {t : Fn n} (h : Run S k t) (p : Bool → (Fin m → Bool) → (Fin n → Bool)) (Stable : Fn n → Prop)
    (nand : ∀ a b, Stable a → Stable b → Stable (meet a b)) (neg : ∀ f, Stable f → Stable (inv f))
    (nt : ¬Stable t) (nc : ∀ c, ¬Const (t ∘ p c))
    (bank : ∀ f ∈ S, Stable f ∨ ((∀ c, Const (f ∘ p c)) ∧ ∃ c, ∀ x, f (p c x) = false))
    (D : Bool → List (Fn m)) (constants : ∀ c, Both (D c)) (base : ∀ c f, f ∈ S → Has (D c) (f ∘ p c)) :
    ∃ c l, l + 2 ≤ k ∧ Run (D c) l (t ∘ p c) := by
  classical
  induction h generalizing D with
  | stop ht => rcases bank _ ht with ht | ht; exact (nt ht).elim; exact (nc false (ht.1 false)).elim
  | @step v k t a b ha hb h ih =>
    by_cases sab : Stable a ∧ Stable b
    · have st := nand a b sab.1 sab.2
      have next : ∀ f ∈ append v a b, Stable f ∨ ((∀ c, Const (f ∘ p c)) ∧ ∃ c, ∀ x, f (p c x) = false) := by
        intro f hf; rcases List.mem_append.mp hf with hf | hf; exact bank _ hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl; exact Or.inl st; exact Or.inl (neg _ st)
      obtain ⟨c, l, hl, hr⟩ := ih nt nc next (fun c => append (D c) (a ∘ p c) (b ∘ p c)) (fun c => old (constants c)) (fun c => extend (p c) (fun f hf => old (base c f hf)) (fresh _ _ _))
      exact ⟨c, l + 1, by omega, .step (base c _ ha).1 (base c _ hb).1 hr⟩
    · have force : ∃ c, ∀ x, meet a b (p c x) = false := by
        by_cases sa : Stable a
        · obtain ⟨c, hc⟩ := ((bank _ hb).resolve_left (fun h => sab ⟨sa, h⟩)).2
          exact ⟨c, fun x => by simp [meet, hc]⟩
        · obtain ⟨c, hc⟩ := ((bank _ ha).resolve_left sa).2
          exact ⟨c, fun x => by simp [meet, hc]⟩
      obtain ⟨c, hc⟩ := force
      have hit : (meet a b ∘ p c) = fun _ => false := funext hc
      have next : ∀ f ∈ append v a b, Stable f ∨ Const (f ∘ p c) := by
        intro f hf; rcases List.mem_append.mp hf with hf | hf
        · exact (bank _ hf).imp_right (fun h => h.1 c)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf; rcases hf with rfl | rfl
          · exact Or.inr ⟨false, hc⟩
          · exact Or.inr ⟨true, fun x => by simp [Function.comp_apply, inv, hc]⟩
      obtain ⟨l, hl, hr⟩ := save h (p c) Stable nand neg nt (nc c) next (D c) (constants c) (extend (p c) (base c) (hit ▸ constants c))
      exact ⟨c, l, by omega, hr⟩
end Pin120546

namespace Coord120546
open Lower120546 Pin120546
abbrev Code (m : Nat) := Option (Fin m)
def pin {n m} (c : Fin n → Code m) (v : Bool) (x : Fin m → Bool) (i : Fin n) := (c i).elim v x
def stable {n m} (c : Fin n → Code m) (f : Fn n) := ∀ x, f (pin c false x) = f (pin c true x)
private theorem both {n} : Both (@start n) := ⟨by simp [start], by change (fun _ => true) ∈ _; simp [start]⟩
private theorem lit {n} (i : Fin n) : Has start (fun x => x i) := by
  constructor <;> apply List.mem_append_right <;> apply List.mem_flatten.mpr <;> exact ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, by simp⟩
theorem casesStart {n} {f : Fn n} (h : f ∈ start) : (∃ b, f = fun _ => b) ∨ ∃ i : Fin n, f = (fun x => x i) ∨ f = (fun x => !(x i)) := by
  rcases List.mem_append.mp h with h | h
  · simp at h; rcases h with rfl | rfl; exact Or.inl ⟨false, rfl⟩; exact Or.inl ⟨true, rfl⟩
  · obtain ⟨l, hl, h⟩ := List.mem_flatten.mp h; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl; exact Or.inr ⟨i, by simpa using h⟩
private theorem negHas {n S} {f : Fn n} (h : Has S f) : Has S (inv f) := ⟨h.2, by rw [show inv (inv f) = f by funext x; simp [inv]]; exact h.1⟩
private theorem available {n m} (c : Fin n → Code m) (v : Bool) (f : Fn n) (hf : f ∈ start) : Has start (f ∘ pin c v) := by
  rcases casesStart hf with ⟨b, rfl⟩ | ⟨i, hi⟩
  · cases b; exact both; exact negHas both
  · cases h : c i with
    | none => rcases hi with rfl | rfl <;> cases v <;> simp only [Function.comp_def, pin, h, Option.elim, Bool.not_true, Bool.not_false] <;> first | exact both | exact negHas both
    | some j => rcases hi with rfl | rfl <;> simp only [Function.comp_def, pin, h, Option.elim] <;> first | exact lit j | exact negHas (lit j)
private theorem bank {n m} (c : Fin n → Code m) (f : Fn n) (hf : f ∈ start) : stable c f ∨ ((∀ b, Const (f ∘ pin c b)) ∧ ∃ b, ∀ x, f (pin c b x) = false) := by
  rcases casesStart hf with ⟨b, rfl⟩ | ⟨i, h⟩
  · exact Or.inl fun _ => rfl
  · cases he : c i with
    | some j => rcases h with rfl | rfl <;> exact Or.inl (by simp [stable, pin, he])
    | none => rcases h with rfl | rfl
              · exact Or.inr ⟨fun b => ⟨b, by simp [pin, he]⟩, false, by simp [pin, he]⟩
              · exact Or.inr ⟨fun b => ⟨!b, by simp [pin, he]⟩, true, by simp [pin, he]⟩
private theorem sand {n m} (c : Fin n → Code m) (a b : Fn n) (ha : stable c a) (hb : stable c b) : stable c (meet a b) := by intro x; simp only [meet, ha x, hb x]
private theorem sneg {n m} (c : Fin n → Code m) (a : Fn n) (h : stable c a) : stable c (inv a) := by intro x; simp only [inv, h x]
theorem one {n m k} (c : Fin n → Code m) (v : Bool) (f : Fn n) (h : Run start k f) (dep : ¬stable c f) (nc : ¬Const (f ∘ pin c v)) : ∃ l, l + 1 ≤ k ∧ Run start l (f ∘ pin c v) :=
  save h _ _ (sand c) (sneg c) dep nc (fun a ha => (bank c a ha).imp_right fun z => z.1 v) _ both (available c v)
theorem two {n m k} (c : Fin n → Code m) (f : Fn n) (h : Run start k f) (dep : ¬stable c f) (nc : ∀ b, ¬Const (f ∘ pin c b)) : ∃ b l, l + 2 ≤ k ∧ Run start l (f ∘ pin c b) :=
  saveTwo h _ _ (sand c) (sneg c) dep nc (bank c) _ (fun _ => both) (available c)
end Coord120546

namespace NoMaj3
open Lower120546 Pin120546 Coord120546

def maj3 : Fn 3 := fun x => (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)
def evalIdx (x : Nat) : Fin 3 → Bool := fun i => x.testBit i.val
def b (f : Fn 3) : BitVec 8 :=
  BitVec.cons (f (evalIdx 7)) (BitVec.cons (f (evalIdx 6)) (BitVec.cons (f (evalIdx 5))
  (BitVec.cons (f (evalIdx 4)) (BitVec.cons (f (evalIdx 3)) (BitVec.cons (f (evalIdx 2))
  (BitVec.cons (f (evalIdx 1)) (BitVec.cons (f (evalIdx 0)) 0#0)))))))
def norm8 (w : BitVec 8) : BitVec 8 := if w[0] then ~~~w else w
def stepOps (x y : BitVec 8) : List (BitVec 8) :=
  [norm8 (x &&& y), norm8 (x &&& ~~~y), norm8 (~~~x &&& y), norm8 (x ||| y)]

theorem b_bit (f : Fn 3) (i : Nat) (hi : i < 8) : (b f)[i] = f (evalIdx i) := by
  interval_cases i <;> simp [b, BitVec.getElem_cons]

theorem b_inv (f : Fn 3) : b (inv f) = ~~~b f := by
  ext i hi; simp [b_bit, inv]

theorem b_meet (f g : Fn 3) : b (meet f g) = b f &&& b g := by
  ext i hi; simp [b_bit, meet]

theorem norm8_not (w : BitVec 8) : norm8 (~~~w) = norm8 w := by
  cases h : w[0] <;> simp [norm8, h]

theorem norm8_and_mem (u v : BitVec 8) : norm8 (u &&& v) ∈ stepOps (norm8 u) (norm8 v) := by
  cases hu : u[0] <;> cases hv : v[0]
  · simp [stepOps, norm8, hu, hv]
  · simp [stepOps, norm8, hu, hv]
  · simp [stepOps, norm8, hu, hv]
  · rw [← norm8_not (u &&& v), BitVec.not_and]
    simp [stepOps, norm8, hu, hv]

theorem stepOps_comm (x y z : BitVec 8) (h : z ∈ stepOps x y) : z ∈ stepOps y x := by
  simp only [stepOps, List.mem_cons, List.not_mem_nil, or_false] at h ⊢
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl (by rw [BitVec.and_comm])
  · exact Or.inr (Or.inr (Or.inl (by rw [BitVec.and_comm])))
  · exact Or.inr (Or.inl (by rw [BitVec.and_comm]))
  · exact Or.inr (Or.inr (Or.inr (by rw [BitVec.or_comm])))

theorem norm8_and_zero_l (u v : BitVec 8) (hu : norm8 u = 0#8) :
    norm8 (u &&& v) = 0#8 ∨ norm8 (u &&& v) = norm8 v := by
  cases h : u[0] <;> simp [norm8, h] at hu
  · rw [hu]; exact Or.inl (by simp [norm8])
  · have hu' : u = BitVec.allOnes 8 := by
      have : u = ~~~0#8 := by rw [← BitVec.not_not (b := u), hu]
      simpa using this
    rw [hu', BitVec.allOnes_and]; exact Or.inr rfl

theorem norm8_and_zero_r (u v : BitVec 8) (hv : norm8 v = 0#8) :
    norm8 (u &&& v) = 0#8 ∨ norm8 (u &&& v) = norm8 u := by
  rw [BitVec.and_comm]; exact norm8_and_zero_l v u hv

theorem norm8_and_eq (u v : BitVec 8) (huv : norm8 u = norm8 v) :
    norm8 (u &&& v) = 0#8 ∨ norm8 (u &&& v) = norm8 u := by
  cases hu : u[0] <;> cases hv : v[0] <;> simp [norm8, hu, hv] at huv
  · rw [huv, BitVec.and_self]; exact Or.inr rfl
  · have h0 : u &&& v = 0#8 := by rw [huv]; ext i hi; simp
    rw [h0]; exact Or.inl (by simp [norm8])
  · have h0 : u &&& v = 0#8 := by rw [← huv]; ext i hi; simp
    rw [h0]; exact Or.inl (by simp [norm8])
  · have hveq : u = v := by rw [← BitVec.not_not (b := u), ← BitVec.not_not (b := v), huv]
    rw [hveq, BitVec.and_self]; exact Or.inr rfl

theorem norm8_maj3 : norm8 (b maj3) = 0xe8#8 := by decide

theorem start3_ok : ∀ f ∈ start (n := 3), norm8 (b f) = 0#8 ∨ norm8 (b f) ∈ [0xaa#8, 0xcc#8, 0xf0#8] := by
  intro f hf
  rcases casesStart hf with ⟨c, rfl⟩ | ⟨i, rfl | rfl⟩
  · cases c
    · exact Or.inl (by decide)
    · exact Or.inl (by decide)
  · fin_cases i
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
  · rw [show (fun x : Fin 3 → Bool => !(x i)) = inv (fun x => x i) from rfl, b_inv, norm8_not]
    fin_cases i
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)

def canReach : Nat → List (BitVec 8) → Bool
  | 0, ws => ws.contains 0xe8#8
  | k + 1, ws =>
    ws.contains 0xe8#8 ||
    ws.any fun x => ws.any fun y =>
      if x.toNat < y.toNat then
        (stepOps x y).any fun z =>
          if z == 0#8 || ws.contains z then false
          else canReach k (z :: ws)
      else false

theorem canReach_mono : ∀ k ws, canReach k ws = true → canReach (k + 1) ws = true
  | 0, ws, h => by simp [canReach] at h ⊢; exact Or.inl h
  | k + 1, ws, h => by
    conv_lhs at h => rw [canReach]
    conv_lhs => rw [canReach]
    simp only [Bool.or_eq_true, List.any_eq_true] at h ⊢
    rcases h with h | ⟨x, hx, y, hy, hxy⟩
    · exact Or.inl h
    · refine Or.inr ⟨x, hx, y, hy, ?_⟩
      by_cases hlt : x.toNat < y.toNat
      · simp only [hlt, ite_true, List.any_eq_true] at hxy ⊢
        obtain ⟨z, hz, hok⟩ := hxy
        refine ⟨z, hz, ?_⟩
        by_cases hbad : (z == 0#8) = true ∨ ws.contains z = true
        · simp only [hbad, ite_true] at hok; cases hok
        · simp only [hbad, ite_false] at hok ⊢; exact canReach_mono k (z :: ws) hok
      · simp only [hlt, ite_false] at hxy; cases hxy

theorem run_canReach {S : List (Fn 3)} {k : Nat} {t : Fn 3} (h : Run S k t) :
    t = maj3 → ∀ {ws : List (BitVec 8)}, (∀ f ∈ S, norm8 (b f) = 0#8 ∨ norm8 (b f) ∈ ws) → canReach k ws = true := by
  induction h with
  | @stop v k t ht =>
    intro htm ws hinv
    subst htm
    have hm : norm8 (b maj3) ∈ ws := (hinv maj3 ht).resolve_left (by rw [norm8_maj3]; decide)
    rw [norm8_maj3] at hm
    cases k <;> simp [canReach, hm]
  | @step v k t a b ha hb tail ih =>
    intro htm ws hinv
    let xa := norm8 (NoMaj3.b a)
    let xb := norm8 (NoMaj3.b b)
    let z := norm8 (NoMaj3.b (meet a b))
    have hinv_next (zmem : z ∈ ws ∨ z = 0#8) : ∀ f ∈ v ++ [meet a b, inv (meet a b)], norm8 (NoMaj3.b f) = 0#8 ∨ norm8 (NoMaj3.b f) ∈ ws := by
      intro f hf
      rcases List.mem_append.mp hf with hf | hf
      · exact hinv f hf
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl
        · rcases zmem with hm | hz0
          · exact Or.inr hm
          · exact Or.inl hz0
        · rw [b_inv, norm8_not]
          rcases zmem with hm | hz0
          · exact Or.inr hm
          · exact Or.inl hz0
    by_cases hskip : z = 0#8 ∨ z ∈ ws
    · exact canReach_mono k ws (ih htm (hinv_next hskip.symm))
    · have hz0 : z ≠ 0#8 := fun e => hskip (Or.inl e)
      have hzw : z ∉ ws := fun e => hskip (Or.inr e)
      have hxa0 : xa ≠ 0#8 := fun e => by
        rcases norm8_and_zero_l (NoMaj3.b a) (NoMaj3.b b) e with h1 | h1
        · exact hz0 (by simpa [z, b_meet] using h1)
        · exact (hinv b hb).elim (fun hb0 => hz0 (by simpa [z, b_meet, hb0] using h1))
            (fun hbw => hzw (by simpa [z, b_meet, h1] using hbw))
      have hxb0 : xb ≠ 0#8 := fun e => by
        rcases norm8_and_zero_r (NoMaj3.b a) (NoMaj3.b b) e with h1 | h1
        · exact hz0 (by simpa [z, b_meet] using h1)
        · exact (hinv a ha).elim (fun ha0 => hz0 (by simpa [z, b_meet, ha0] using h1))
            (fun haw => hzw (by simpa [z, b_meet, h1] using haw))
      have hxaw : xa ∈ ws := (hinv a ha).resolve_left hxa0
      have hxbw : xb ∈ ws := (hinv b hb).resolve_left hxb0
      have hxab : xa ≠ xb := fun e => by
        rcases norm8_and_eq (NoMaj3.b a) (NoMaj3.b b) e with h1 | h1
        · exact hz0 (by simpa [z, b_meet] using h1)
        · exact hzw (by simpa [z, b_meet, h1] using hxaw)
      have hnatne : xa.toNat ≠ xb.toNat := fun e => hxab (BitVec.toNat_inj.mp e)
      have hsub : canReach k (z :: ws) = true := by
        apply ih htm
        intro f hf
        rcases List.mem_append.mp hf with hf | hf
        · exact (hinv f hf).imp_right (fun hm => List.mem_cons_of_mem z hm)
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
          rcases hf with rfl | rfl
          · exact Or.inr List.mem_cons_self
          · rw [b_inv, norm8_not]; exact Or.inr List.mem_cons_self
      have hzstep : z ∈ stepOps xa xb := by simpa [z, b_meet, xa, xb] using norm8_and_mem (NoMaj3.b a) (NoMaj3.b b)
      simp only [canReach, Bool.or_eq_true, List.any_eq_true]
      rcases lt_or_gt_of_ne hnatne with hlt | hgt
      · exact Or.inr ⟨xa, hxaw, xb, hxbw, by simp [hlt, List.any_eq_true]; exact ⟨z, hzstep, by simp [hz0, hzw, hsub]⟩⟩
      · exact Or.inr ⟨xb, hxbw, xa, hxaw, by simp [hgt, List.any_eq_true]; exact ⟨z, stepOps_comm xa xb z hzstep, by simp [hz0, hzw, hsub]⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem canReach3_false : canReach 3 [0xaa#8, 0xcc#8, 0xf0#8] = false := by decide +kernel

theorem noMaj3 : ¬ Run start 3 maj3 := fun h => by
  have h1 := run_canReach h rfl start3_ok
  rw [canReach3_false] at h1
  exact Bool.false_ne_true h1

end NoMaj3

namespace Physical120546
open PEqualNP.CircuitLowerBounds Lower120546

private def neg {n} (f : Fn n) : Fn n := fun x => !(f x)
private def Dual {n} (v : List (Fn n)) (f : Fn n) := f ∈ v ∧ neg f ∈ v
private abbrev zeroF {n} : Fn n := fun _ => false
private theorem dualNeg {n} {v : List (Fn n)} {f} (h : Dual v f) : Dual v (neg f) := by
  have e : neg (neg f) = f := by funext x; simp [neg]
  exact ⟨h.2, e.symm ▸ h.1⟩
private theorem dualIncl {n} {v w : List (Fn n)} {f} (sub : v ⊆ w) (h : Dual v f) : Dual w f := ⟨sub h.1, sub h.2⟩
private theorem raise {n} {v : List (Fn n)} {k t} (h : Run v k t) : Run v (k + 1) t := by
  induction h with
  | stop hm => exact .stop hm
  | step ha hb _ ih => exact .step ha hb ih

private def value {n} (ws : List (Fn n)) (g : Gate) : Fn n := fun x =>
  g.op.eval (g.inputs.map fun i => (ws.getD i zeroF) x)
private def extend {n} (ws : List (Fn n)) (g : Gate) := ws ++ [value ws g]
private def scalar (ws : List Bool) (g : Gate) := ws ++ [g.op.eval (g.inputs.map fun i => ws.getD i false)]
private abbrev Good (g : Gate) := (g.op = .and ∨ g.op = .or ∨ g.op = .not) ∧ g.inputs.length ≤ 2
private def cost (g : Gate) := match g.op with | .not => 0 | _ => 1

private theorem takeGate {n k} {v ws : List (Fn n)} {t : Fn n} (g : Gate) (ok : Good g)
    (hz : Dual v zeroF) (hw : ∀ i, Dual v (ws.getD i zeroF))
    (cont : ∀ u : List (Fn n), v ⊆ u → Dual u (value ws g) → Run u k t) : Run v (k + cost g) t := by
  rcases g with ⟨op, ins⟩
  obtain ⟨hOp, hlen⟩ := ok
  cases ins with
  | nil => rcases hOp with rfl | rfl | rfl
           · exact raise (cont v (fun _ h => h) (dualNeg hz))
           · exact raise (cont v (fun _ h => h) hz)
           · exact cont v (fun _ h => h) (dualNeg hz)
  | cons a l => cases l with
    | nil => rcases hOp with rfl | rfl | rfl
             · apply raise; apply cont _ (fun _ h => h)
               convert hw a using 1; funext x; simp [value, GateOp.eval]
             · apply raise; apply cont _ (fun _ h => h)
               convert hw a using 1; funext x; simp [value, GateOp.eval]
             · exact cont v (fun _ h => h) (dualNeg (hw a))
    | cons b tail =>
      have hnil : tail = [] := by simpa using hlen
      subst tail
      rcases hOp with rfl | rfl | rfl
      · apply Run.step (hw a).1 (hw b).1
        apply cont _ (List.subset_append_left ..)
        constructor <;> apply List.mem_append_right <;> simp only [List.mem_cons, List.not_mem_nil, or_false]
        · left; funext x; simp [value, GateOp.eval]
        · right; funext x; simp [value, neg, GateOp.eval]
      · apply Run.step (hw a).2 (hw b).2
        apply cont _ (List.subset_append_left ..)
        constructor <;> apply List.mem_append_right <;> simp only [List.mem_cons, List.not_mem_nil, or_false]
        · right; funext x; simp [value, neg, GateOp.eval]
        · left; funext x; simp [value, neg, GateOp.eval]
      · exact cont v (fun _ h => h) (dualNeg (hw a))

private theorem avail {n} {v ws : List (Fn n)} (hz : Dual v zeroF) (hw : ∀ f ∈ ws, Dual v f)
    (i : Nat) : Dual v (ws.getD i zeroF) := by
  by_cases h : i < ws.length
  · rw [List.getD_eq_getElem _ _ h]; exact hw _ (List.getElem_mem _)
  · simpa [List.getD_eq_getElem?_getD, h] using hz

private theorem compile {n} (gs : List Gate) (o : Nat) (ws v : List (Fn n))
    (hgood : ∀ g ∈ gs, Good g) (hz : Dual v zeroF) (hw : ∀ f ∈ ws, Dual v f) :
    Run v (gs.map cost).sum ((gs.foldl extend ws).getD o zeroF) := by
  induction gs generalizing v ws with
  | nil => exact .stop (avail hz hw o).1
  | cons g gs ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_comm, List.foldl_cons]
    apply takeGate g (hgood _ List.mem_cons_self) hz (avail hz hw)
    intro u sub hval
    apply ih _ _ (fun q hq => hgood q (List.mem_cons_of_mem _ hq)) (dualIncl sub hz)
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact dualIncl sub (hw _ h)
    · obtain rfl := List.mem_singleton.mp h; exact hval

private theorem readMap {n} (x : Fin n → Bool) (ws : List (Fn n)) (i : Nat) :
    (ws.map (fun f => f x)).getD i false = ws.getD i zeroF x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]; cases ws[i]? <;> rfl
private theorem foldMap {n} (x : Fin n → Bool) (gs : List Gate) (ws : List (Fn n)) :
    (gs.foldl extend ws).map (fun f => f x) = gs.foldl scalar (ws.map fun f => f x) := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih => simp only [List.foldl_cons, ih, extend, List.map_append, List.map_cons, List.map_nil, scalar, value, readMap]

private theorem cost_le (gs : List Gate) : (gs.map cost).sum ≤ gs.length := by
  induction gs with
  | nil => decide
  | cons g gs ih => cases g with | mk op ins => cases op <;> simp [cost] at * <;> omega
private theorem cost_lt {gs : List Gate} (h : ∃ g ∈ gs, g.op = .not) : (gs.map cost).sum < gs.length := by
  induction gs with
  | nil => simp at h
  | cons g gs ih =>
    by_cases hg : g.op = .not
    · have h0 : cost g = 0 := by simp [cost, hg]
      simpa [h0] using Nat.lt_succ_of_le (cost_le gs)
    · have htail : ∃ q ∈ gs, q.op = .not := by
        obtain ⟨q, hq, hop⟩ := h; rcases List.mem_cons.mp hq with rfl | hmem
        · contradiction
        · exact ⟨q, hmem, hop⟩
      have hcost : cost g ≤ 1 := by cases g with | mk op ins => cases op <;> simp [cost]
      simp; specialize ih htail; omega

theorem normalize {n} (gs : List Gate) (o : Nat) (hgood : ∀ g ∈ gs, Good g)
    (hnot : ∃ g ∈ gs, g.op = .not) (t : Fn n)
    (rep : ∀ x, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = t x) :
    ∃ k, k + 1 ≤ gs.length ∧ Run start k t := by
  let raw : List (Fn n) := List.ofFn fun i : Fin n => fun x => x i
  have hz : Dual (start (n := n)) zeroF := ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have hin : ∀ f ∈ raw, Dual start f := by
    intro f hf; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
    have hh : [fun x : Fin n → Bool => x i, fun x => !(x i)] ∈
        List.ofFn (fun j : Fin n => [fun x => x j, fun x => !(x j)]) := List.mem_ofFn.mpr ⟨i, rfl⟩
    constructor <;> apply List.mem_append_right <;> apply List.mem_flatten.mpr
    · exact ⟨_, hh, List.mem_cons_self⟩
    · exact ⟨_, hh, List.mem_cons_of_mem _ List.mem_cons_self⟩
  have h := compile gs o raw start hgood hz hin
  have heq : (gs.foldl extend raw).getD o zeroF = t := by
    funext x
    rw [← readMap, foldMap]
    simp only [raw, List.map_ofFn, Function.comp_def]; exact rep x
  exact ⟨_, cost_lt hnot, heq ▸ h⟩

theorem convertOfLower {n} {t : Fn n} {gs ms : List Gate} {o out : Nat}
    (hgood : ∀ g ∈ gs, Good g) (rep : ∀ x, Circuit.eval ⟨gs, o⟩ (List.ofFn x) = t x)
    (hmono : ∀ g ∈ ms, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2)
    (hrep : ∀ x, Circuit.eval ⟨ms, out⟩ (List.ofFn x) = t x)
    (lower : ∀ k, Run start k t → ms.length ≤ k + 1) :
    ∃ (ls : List Gate) (z : Nat), (∀ g ∈ ls, (g.op = .and ∨ g.op = .or) ∧ g.inputs.length ≤ 2) ∧
      ls.length ≤ gs.length ∧ ∀ x, Circuit.eval ⟨ls, z⟩ (List.ofFn x) = t x := by
  by_cases h : ∃ g ∈ gs, g.op = .not
  · obtain ⟨k, hk, hr⟩ := normalize gs o hgood h t rep
    exact ⟨ms, out, hmono, le_trans (lower k hr) hk, hrep⟩
  · refine ⟨gs, o, ?_, le_rfl, rep⟩
    intro g hg
    obtain ⟨ho, hf⟩ := hgood g hg
    exact ⟨ho.imp_right (fun q => q.resolve_right (fun hn => h ⟨g, hg, hn⟩)), hf⟩
end Physical120546

namespace Witness120546
open PEqualNP.CircuitLowerBounds

def edges : List Nat := [0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7]

def graph (x : Fin 8 → Bool) : Bool := decide (∃ i < edges.length / 2,
  (List.ofFn x).getD (edges.getD (2 * i) 0) false = true ∧
  (List.ofFn x).getD (edges.getD (2 * i + 1) 0) false = true)

def gates : List Gate := [
  ⟨.or, [0, 1]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [8, 9]⟩, ⟨.or, [4, 5]⟩,
  ⟨.and, [10, 11]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [9, 5]⟩, ⟨.and, [13, 14]⟩,
  ⟨.and, [3, 7]⟩, ⟨.or, [12, 15]⟩, ⟨.or, [17, 16]⟩]

theorem size : gates.length = 11 := rfl
theorem mono : ∀ g ∈ gates, (g.op = GateOp.and ∨ g.op = GateOp.or) ∧ g.inputs.length ≤ 2 := by
  simp [gates]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem computes : ∀ x : Fin 8 → Bool, Circuit.eval ⟨gates, 18⟩ (List.ofFn x) = graph x := by
  decide +kernel

end Witness120546

namespace Complete120546
open Coord120546 Pin120546 Lower120546 Witness120546 NoMaj3

def c3 : Fin 8 → Code 7 := ![some 0, some 1, some 2, none, some 3, some 4, some 5, some 6]
def c0 : Fin 7 → Code 6 := ![none, some 0, some 1, some 2, some 3, some 4, some 5]
def c1 : Fin 6 → Code 5 := ![none, some 0, some 1, some 2, some 3, some 4]
def c4 : Fin 5 → Code 4 := ![some 0, none, some 1, some 2, some 3]
def c7 : Fin 4 → Code 3 := ![some 0, some 1, some 2, none]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem lower (k) (h : Run start k graph) : 10 ≤ k := by
  have d3 : ¬stable c3 graph := by unfold stable; decide +kernel
  have n3 : ∀ b, ¬Const (graph ∘ pin c3 b) := by unfold Const; decide +kernel
  obtain ⟨b, j, hj, hjrun⟩ := two c3 graph h d3 n3
  change Run start j (graph ∘ pin c3 b) at hjrun
  have f0_nc : ¬Const ((graph ∘ pin c3 b) ∘ pin c0 false) := by cases b <;> unfold Const <;> decide +kernel
  have f0_ns : ¬stable c0 (graph ∘ pin c3 b) := by cases b <;> unfold stable <;> decide +kernel
  obtain ⟨j1, hj1, hrun1⟩ := one c0 false (graph ∘ pin c3 b) hjrun f0_ns f0_nc
  have f1_nc : ¬Const (((graph ∘ pin c3 b) ∘ pin c0 false) ∘ pin c1 false) := by cases b <;> unfold Const <;> decide +kernel
  have f1_ns : ¬stable c1 ((graph ∘ pin c3 b) ∘ pin c0 false) := by cases b <;> unfold stable <;> decide +kernel
  obtain ⟨j2, hj2, hrun2⟩ := one c1 false _ hrun1 f1_ns f1_nc
  have f4_nc : ¬Const ((((graph ∘ pin c3 b) ∘ pin c0 false) ∘ pin c1 false) ∘ pin c4 false) := by cases b <;> unfold Const <;> decide +kernel
  have f4_ns : ¬stable c4 (((graph ∘ pin c3 b) ∘ pin c0 false) ∘ pin c1 false) := by cases b <;> unfold stable <;> decide +kernel
  obtain ⟨j3, hj3, hrun3⟩ := one c4 false _ hrun2 f4_ns f4_nc
  have f7_nc : ¬Const (((((graph ∘ pin c3 b) ∘ pin c0 false) ∘ pin c1 false) ∘ pin c4 false) ∘ pin c7 false) := by cases b <;> unfold Const <;> decide +kernel
  have f7_ns : ¬stable c7 ((((graph ∘ pin c3 b) ∘ pin c0 false) ∘ pin c1 false) ∘ pin c4 false) := by cases b <;> unfold stable <;> decide +kernel
  obtain ⟨j4, hj4, hrun4⟩ := one c7 false _ hrun3 f7_ns f7_nc
  have eq : (((((graph ∘ pin c3 b) ∘ pin c0 false) ∘ pin c1 false) ∘ pin c4 false) ∘ pin c7 false) = maj3 := by
    cases b <;> exact funext (by decide +kernel)
  rw [eq] at hrun4
  by_contra! small
  exact noMaj3 (weaken hrun4 (by omega))

end Complete120546

end PEqualNP.Outside.L_meta_120546_aux

open PEqualNP.Outside.L_meta_120546_aux
theorem PEqualNP.Outside.L_meta_120546 : ∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 0, 5, 1, 5, 2, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 2, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true) := by
  intro gates o fan _ rep
  apply Physical120546.convertOfLower fan rep Witness120546.mono Witness120546.computes
  intro k h; rw [Witness120546.size]; have := Complete120546.lower k h; omega
